// Command dred-tms implements the Wave 3.1 (#2) zero-dependency Typed
// Truth-Maintenance System CLI backed by dred-egglog's formally proved
// decremental congruence-closure engine (DRed-CC) plus deterministic 2-pass
// stratified negation for open conjectures and unbeaten records.
//
// Zero external Go dependencies (Go stdlib + github.com/inSeas0n/dred-egglog).
// Strictly read-only on all repositories and configs; consumes typed JSONL
// (from `rc ledger export-jsonl` and optional typed relation files) and emits
// deterministic JSON with minimal cycle-free ProofDAG justification traces.
package main

import (
	"bufio"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"slices"
	"sort"
	"strings"
	"time"

	egglog "github.com/inSeas0n/dred-egglog"
)

const tmsVersion = "0.1.0"

// Typed Stratum-0 operators, relations, and join-semilattice status bits.
const (
	opTarget     egglog.OpID = 1
	opWitness    egglog.OpID = 2
	opStatusTerm egglog.OpID = 3
	opWitnessOf  egglog.OpID = 4

	relReducesTo     egglog.RelID = 1 // reduces_to(targetA, targetB)
	relTargetWitness egglog.RelID = 2 // target_witness(target, witness)

	latMeta    egglog.LatID = 0 // non-propagating unary flags (zero rule listeners!)
	latSettled egglog.LatID = 1 // settled(target) propagation lattice
	latBeaten  egglog.LatID = 2 // record_beaten(target) propagation lattice

	bitActive        uint64 = 1 << 0 // on latMeta: active_conjecture(target)
	bitPublished     uint64 = 1 << 1 // on latMeta: published_record(target)
	bitAdvisory      uint64 = 1 << 2 // on latMeta: advisory_review(target) -- NEVER auto-settles
	bitWitnessKilled uint64 = 1 << 3 // on latMeta: witness_killed(witness)

	bitSettled      uint64 = 1 << 0 // on latSettled: settled(target)
	bitRecordBeaten uint64 = 1 << 0 // on latBeaten: record_beaten(target)
)

// TypedFact is one canonical typed EDB assertion or retraction loaded from JSONL.
type TypedFact struct {
	FactID string `json:"fact_id"`
	Rel    string `json:"rel"`
	A      string `json:"a"`
	B      string `json:"b,omitempty"`
	Source string `json:"source,omitempty"`
}

// ProofNodeJSON is a compact, deterministic serialization of egglog.ProofNode.
type ProofNodeJSON struct {
	ID       int    `json:"id"`
	Kind     string `json:"kind"`
	Left     string `json:"left"`
	Right    string `json:"right"`
	RuleName string `json:"rule_name,omitempty"`
	AxiomID  string `json:"axiom_id,omitempty"`
	Reversed bool   `json:"reversed,omitempty"`
	Children []int  `json:"children,omitempty"`
}

// ProofDAGJSON is a compact, cycle-free equality proof trace from ExplainDAG.
type ProofDAGJSON struct {
	TargetA    string          `json:"target_a"`
	TargetB    string          `json:"target_b"`
	RootID     int             `json:"root_id"`
	Epoch      uint64          `json:"epoch"`
	Valid      bool            `json:"valid"`
	UsedAxioms []string        `json:"used_axioms"`
	Nodes      []ProofNodeJSON `json:"nodes"`
}

// BlockedTarget describes one blocked conjecture or beaten record with its
// deterministic justification trace (congruence ProofDAG and/or reduction chain).
type BlockedTarget struct {
	TargetID       string        `json:"target_id"`
	Reasons        []string      `json:"reasons"`
	ClassMembers   []string      `json:"class_members"`
	ReductionChain []string      `json:"reduction_chain,omitempty"`
	ProofDAG       *ProofDAGJSON `json:"proof_dag,omitempty"`
}

// TMSReport is the deterministic output of 2-pass stratified evaluation
// (Stratum-0 monotone DRed-CC fixpoint -> Stratum-1 stratified negation).
type TMSReport struct {
	OK                 bool                    `json:"ok"`
	Version            string                  `json:"version"`
	DurationMS         float64                 `json:"duration_ms"`
	Epoch              uint64                  `json:"epoch"`
	FactsLoaded        int                     `json:"facts_loaded"`
	RetractionsApplied int                     `json:"retractions_applied"`
	OpenConjectures    []string                `json:"open_conjectures"`
	SettledConjectures []string                `json:"settled_conjectures"`
	UnbeatenRecords    []string                `json:"unbeaten_records"`
	BeatenRecords      []string                `json:"beaten_records"`
	KilledWitnesses    []string                `json:"killed_witnesses"`
	AdvisoryReviews    []string                `json:"advisory_reviews"`
	BlockedTargets     []BlockedTarget         `json:"blocked_targets"`
	EquivClasses       [][]string              `json:"equiv_classes"`
	WitnessClasses     [][]string              `json:"witness_classes"`
	Explains           map[string]ProofDAGJSON `json:"explains,omitempty"`
	EngineStats        egglog.Stats            `json:"engine_stats"`
	InvariantsOK       bool                    `json:"invariants_ok"`
	Error              string                  `json:"error,omitempty"`
}

const numShards = 16

type compiledFact struct {
	terms    [4]egglog.RawID
	numTerms uint8
	hasU     bool
	union    egglog.UnionPair
	hasF     bool
	fact     egglog.FactKey
	hasL     bool
	lat      egglog.LatticeContrib
}

// TMSEngine wraps *egglog.Engine with typed research-layer EDB management and
// 2-pass stratified negation. Facts are sharded across 64 deterministic FileIDs
// so bulk loads minimize snapshot normalization overhead while single-fact
// retractions hit dred-egglog's single-file fast path cleanly.
type TMSEngine struct {
	engine           *egglog.Engine
	shards           [numShards]map[string]compiledFact
	factsLoaded      int
	retractCount     int
	enableStatusCong bool // when true, intern status(X)/witness_of(W) for congruence witnesses
}

// NewTMSEngine constructs a fresh Stratum-0 DRed-CC TMS engine with all
// monotone equational and reduction rules registered.
func NewTMSEngine(enableStatusCong bool) *TMSEngine {
	e := egglog.NewEngine(egglog.Config{})
	registerTMSRules(e)
	t := &TMSEngine{
		engine:           e,
		enableStatusCong: enableStatusCong,
	}
	for i := range numShards {
		t.shards[i] = make(map[string]compiledFact)
	}
	return t
}

// Zero-allocation FNV-1a shard hash over factID.
func shardFor(factID string) int {
	var h uint32 = 2166136261
	for i := 0; i < len(factID); i++ {
		h ^= uint32(factID[i])
		h *= 16777619
	}
	return int(h % numShards)
}

func registerTMSRules(e *egglog.Engine) {
	// R1: reduces_to(a, b) & settled(b) => settled(a) via dedicated latSettled lattice.
	e.AddRule(egglog.Rule{
		Name: "reduces_to_settled",
		Body: []egglog.BodyAtom{
			{Kind: egglog.AtomRel, Rel: relReducesTo, Arity: 2, Vars: [5]uint8{0, 1}},
			{Kind: egglog.AtomLatGuard, Lat: latSettled, Vars: [5]uint8{1}, Mask: bitSettled},
		},
		Actions: []egglog.HeadAction{
			{Kind: egglog.ActionLat, Lat: latSettled, Vars: [5]uint8{0}, Bits: bitSettled},
		},
	})
	// R2: reduces_to(a, b) & record_beaten(b) => record_beaten(a) via dedicated latBeaten lattice.
	e.AddRule(egglog.Rule{
		Name: "reduces_to_record_beaten",
		Body: []egglog.BodyAtom{
			{Kind: egglog.AtomRel, Rel: relReducesTo, Arity: 2, Vars: [5]uint8{0, 1}},
			{Kind: egglog.AtomLatGuard, Lat: latBeaten, Vars: [5]uint8{1}, Mask: bitRecordBeaten},
		},
		Actions: []egglog.HeadAction{
			{Kind: egglog.ActionLat, Lat: latBeaten, Vars: [5]uint8{0}, Bits: bitRecordBeaten},
		},
	})
}

func makeFact(rel egglog.RelID, args ...egglog.RawID) egglog.FactKey {
	var fk egglog.FactKey
	fk.Rel = rel
	fk.Arity = uint8(len(args))
	for i, a := range args {
		fk.Args[i] = a
	}
	return fk
}

func (t *TMSEngine) compileFact(f TypedFact) (compiledFact, error) {
	var cf compiledFact
	addTarget := func(name string) egglog.RawID {
		id := t.engine.InternConst(opTarget, name)
		cf.terms[cf.numTerms] = id
		cf.numTerms++
		if t.enableStatusCong {
			st := t.engine.InternApp(opStatusTerm, id)
			cf.terms[cf.numTerms] = st
			cf.numTerms++
		}
		return id
	}
	addWitness := func(name string) egglog.RawID {
		id := t.engine.InternConst(opWitness, name)
		cf.terms[cf.numTerms] = id
		cf.numTerms++
		if t.enableStatusCong {
			w := t.engine.InternApp(opWitnessOf, id)
			cf.terms[cf.numTerms] = w
			cf.numTerms++
		}
		return id
	}

	a := strings.TrimSpace(f.A)
	b := strings.TrimSpace(f.B)
	switch f.Rel {
	case "active_conjecture":
		if a == "" {
			return cf, errors.New("active_conjecture requires non-empty 'a'")
		}
		ta := addTarget(a)
		cf.hasL = true
		cf.lat = egglog.LatticeContrib{Lat: latMeta, Target: ta, Bits: bitActive}
	case "published_record":
		if a == "" {
			return cf, errors.New("published_record requires non-empty 'a'")
		}
		ta := addTarget(a)
		cf.hasL = true
		cf.lat = egglog.LatticeContrib{Lat: latMeta, Target: ta, Bits: bitPublished}
	case "settled":
		if a == "" {
			return cf, errors.New("settled requires non-empty 'a'")
		}
		ta := addTarget(a)
		cf.hasL = true
		cf.lat = egglog.LatticeContrib{Lat: latSettled, Target: ta, Bits: bitSettled}
	case "record_beaten":
		if a == "" {
			return cf, errors.New("record_beaten requires non-empty 'a'")
		}
		ta := addTarget(a)
		cf.hasL = true
		cf.lat = egglog.LatticeContrib{Lat: latBeaten, Target: ta, Bits: bitRecordBeaten}
	case "advisory_review":
		if a == "" {
			return cf, errors.New("advisory_review requires non-empty 'a'")
		}
		ta := addTarget(a)
		cf.hasL = true
		cf.lat = egglog.LatticeContrib{Lat: latMeta, Target: ta, Bits: bitAdvisory}
	case "equiv_conjecture":
		if a == "" || b == "" {
			return cf, errors.New("equiv_conjecture requires non-empty 'a' and 'b'")
		}
		ta := addTarget(a)
		tb := addTarget(b)
		if ta != tb {
			cf.hasU = true
			cf.union = egglog.UnionPair{A: ta, B: tb}
		}
	case "reduces_to":
		if a == "" || b == "" {
			return cf, errors.New("reduces_to requires non-empty 'a' and 'b'")
		}
		ta := addTarget(a)
		tb := addTarget(b)
		cf.hasF = true
		cf.fact = makeFact(relReducesTo, ta, tb)
	case "isomorphic_witness":
		if a == "" || b == "" {
			return cf, errors.New("isomorphic_witness requires non-empty 'a' and 'b'")
		}
		wa := addWitness(a)
		wb := addWitness(b)
		if wa != wb {
			cf.hasU = true
			cf.union = egglog.UnionPair{A: wa, B: wb}
		}
	case "witness_killed":
		if a == "" {
			return cf, errors.New("witness_killed requires non-empty 'a'")
		}
		wa := addWitness(a)
		cf.hasL = true
		cf.lat = egglog.LatticeContrib{Lat: latMeta, Target: wa, Bits: bitWitnessKilled}
	case "target_witness":
		if a == "" || b == "" {
			return cf, errors.New("target_witness requires non-empty 'a' and 'b'")
		}
		ta := addTarget(a)
		wb := addWitness(b)
		cf.hasF = true
		cf.fact = makeFact(relTargetWitness, ta, wb)
	default:
		return cf, fmt.Errorf("unsupported typed relation %q", f.Rel)
	}
	return cf, nil
}

func (t *TMSEngine) buildShardSnapshot(s int) egglog.FileSnapshot {
	m := t.shards[s]
	n := len(m)
	snap := egglog.FileSnapshot{
		Lattices: make([]egglog.LatticeContrib, 0, n),
	}
	for _, cf := range m {
		if t.enableStatusCong || (!cf.hasF && !cf.hasU && !cf.hasL) {
			snap.Terms = append(snap.Terms, cf.terms[:cf.numTerms]...)
		}
		if cf.hasU {
			snap.Unions = append(snap.Unions, cf.union)
		}
		if cf.hasF {
			snap.Facts = append(snap.Facts, cf.fact)
		}
		if cf.hasL {
			snap.Lattices = append(snap.Lattices, cf.lat)
		}
	}
	return snap
}

func (t *TMSEngine) flushShards(dirty *[numShards]bool) {
	var removed []egglog.FileID
	var updated map[egglog.FileID]egglog.FileSnapshot
	for s := range numShards {
		if !dirty[s] {
			continue
		}
		dirty[s] = false
		fid := egglog.FileID(s + 1)
		if len(t.shards[s]) == 0 {
			removed = append(removed, fid)
			continue
		}
		if updated == nil {
			updated = make(map[egglog.FileID]egglog.FileSnapshot)
		}
		updated[fid] = t.buildShardSnapshot(s)
	}
	if len(removed) > 0 || len(updated) > 0 {
		t.engine.ApplyFileEdits(removed, updated)
	}
}

// ApplyBatch atomically inserts a batch of typed assertions and retractions in
// strict stream order, coalescing across 64 deterministic FileID shards.
func (t *TMSEngine) ApplyBatch(facts []TypedFact) error {
	var dirty [numShards]bool
	for idx, f := range facts {
		if f.Rel == "retract" {
			t.flushShards(&dirty)
			targetFactID := strings.TrimSpace(f.A)
			if targetFactID == "" {
				targetFactID = strings.TrimSpace(f.FactID)
			}
			t.RetractFact(targetFactID)
			continue
		}
		fidKey := strings.TrimSpace(f.FactID)
		if fidKey == "" {
			fidKey = fmt.Sprintf("auto:%d:%s:%s:%s", t.factsLoaded+idx, f.Rel, f.A, f.B)
		}
		cf, err := t.compileFact(f)
		if err != nil {
			return fmt.Errorf("fact %q: %w", fidKey, err)
		}
		s := shardFor(fidKey)
		t.shards[s][fidKey] = cf
		dirty[s] = true
		t.factsLoaded++
	}
	t.flushShards(&dirty)
	return nil
}

// AssertFact inserts or updates a single typed fact incrementally via the
// single-file fast path in dred-egglog.
func (t *TMSEngine) AssertFact(f TypedFact) error {
	fidKey := strings.TrimSpace(f.FactID)
	if fidKey == "" {
		fidKey = fmt.Sprintf("auto:%d:%s:%s:%s", t.factsLoaded, f.Rel, f.A, f.B)
	}
	cf, err := t.compileFact(f)
	if err != nil {
		return err
	}
	s := shardFor(fidKey)
	t.shards[s][fidKey] = cf
	t.factsLoaded++
	t.engine.ApplyFileEdits(nil, map[egglog.FileID]egglog.FileSnapshot{
		egglog.FileID(s + 1): t.buildShardSnapshot(s),
	})
	return nil
}

// RetractFact removes factID incrementally via DRed-CC single-shard update/retract.
func (t *TMSEngine) RetractFact(factID string) bool {
	factID = strings.TrimSpace(factID)
	if factID == "" {
		return false
	}
	s := shardFor(factID)
	if _, ok := t.shards[s][factID]; !ok {
		return false
	}
	delete(t.shards[s], factID)
	t.retractCount++
	fid := egglog.FileID(s + 1)
	if len(t.shards[s]) == 0 {
		t.engine.Retract(fid)
	} else {
		t.engine.ApplyFileEdits(nil, map[egglog.FileID]egglog.FileSnapshot{
			fid: t.buildShardSnapshot(s),
		})
	}
	return true
}

func (t *TMSEngine) formatTerm(id egglog.RawID) string {
	tk, ok := t.engine.TermOf(id)
	if !ok {
		return fmt.Sprintf("raw#%d", id)
	}
	switch tk.Op {
	case opTarget:
		return tk.ConstKey
	case opWitness:
		return "witness:" + tk.ConstKey
	case opStatusTerm:
		return "status(" + t.formatTerm(tk.Children[0]) + ")"
	case opWitnessOf:
		return "witness_of(" + t.formatTerm(tk.Children[0]) + ")"
	default:
		if tk.Arity == 0 {
			return tk.ConstKey
		}
		return fmt.Sprintf("op%d#%d", tk.Op, id)
	}
}

func (t *TMSEngine) convertProofDAG(dag *egglog.ProofDAG) *ProofDAGJSON {
	if dag == nil {
		return nil
	}
	valid := t.engine.ValidateProofDAG(dag) == nil
	axioms := make([]string, 0, len(dag.UsedAxioms))
	for _, ax := range dag.UsedAxioms {
		axioms = append(axioms, fmt.Sprintf("%s:%s(%s=%s)", ax.Kind, ax.RuleName, t.formatTerm(ax.EndpointA), t.formatTerm(ax.EndpointB)))
	}
	sort.Strings(axioms)

	nodes := make([]ProofNodeJSON, 0, len(dag.Nodes))
	for _, n := range dag.Nodes {
		nodes = append(nodes, ProofNodeJSON{
			ID:       n.ID,
			Kind:     n.Kind.String(),
			Left:     t.formatTerm(n.Left),
			Right:    t.formatTerm(n.Right),
			RuleName: n.RuleName,
			AxiomID:  n.AxiomID,
			Reversed: n.Reversed,
			Children: append([]int(nil), n.Children...),
		})
	}
	return &ProofDAGJSON{
		TargetA:    t.formatTerm(dag.TargetA),
		TargetB:    t.formatTerm(dag.TargetB),
		RootID:     dag.RootID,
		Epoch:      dag.Epoch,
		Valid:      valid,
		UsedAxioms: axioms,
		Nodes:      nodes,
	}
}

// ExplainTargets extracts a validated, minimal, cycle-free ProofDAG between two
// targets (or their status(T) congruence wrappers when enabled).
func (t *TMSEngine) ExplainTargets(aName, bName string) (*ProofDAGJSON, error) {
	aID, okA := t.engine.LookupConst(opTarget, aName)
	bID, okB := t.engine.LookupConst(opTarget, bName)
	if !okA || !okB {
		return nil, fmt.Errorf("unknown target(s): %q, %q", aName, bName)
	}
	if !t.engine.Connected(aID, bID) {
		return nil, fmt.Errorf("targets %q and %q are not equivalent", aName, bName)
	}
	if t.enableStatusCong {
		sa := t.engine.InternApp(opStatusTerm, aID)
		sb := t.engine.InternApp(opStatusTerm, bID)
		if t.engine.IsActiveTerm(sa) && t.engine.IsActiveTerm(sb) && t.engine.Connected(sa, sb) {
			dag, err := t.engine.ExplainDAG(sa, sb)
			if err == nil {
				return t.convertProofDAG(dag), nil
			}
		}
	}
	dag, err := t.engine.ExplainDAG(aID, bID)
	if err != nil {
		return nil, err
	}
	return t.convertProofDAG(dag), nil
}

// Evaluate runs Pass 2 (Stratified Negation) strictly over the converged
// Stratum-0 DRed-CC fixpoint and produces a deterministic TMSReport.
func (t *TMSEngine) Evaluate(explainPairs [][2]string, includeProofs bool) TMSReport {
	t0 := time.Now()
	invOK := true

	// Collect all currently active target and witness RawIDs from Stratum-0 in one pass.
	type liveEntry struct {
		name string
		id   egglog.RawID
		cid  egglog.ClassID
	}
	live := t.engine.LiveTerms()
	targets := make([]liveEntry, 0, len(live))
	witnesses := make([]liveEntry, 0)
	type classState struct {
		meta    uint64
		settled bool
		beaten  bool
	}
	classStates := make(map[egglog.ClassID]classState, len(live))
	targetClasses := make(map[egglog.ClassID][]string, len(live))
	witnessClasses := make(map[egglog.ClassID][]string)

	for _, id := range live {
		tk, ok := t.engine.TermOf(id)
		if !ok || tk.Arity != 0 {
			continue
		}
		cid := t.engine.Find(id)
		if cid == egglog.InvalidClass {
			continue
		}
		switch tk.Op {
		case opTarget:
			targets = append(targets, liveEntry{name: tk.ConstKey, id: id, cid: cid})
			targetClasses[cid] = append(targetClasses[cid], tk.ConstKey)
			if _, seen := classStates[cid]; !seen {
				classStates[cid] = classState{
					meta:    t.engine.LatticeValue(latMeta, id),
					settled: (t.engine.LatticeValue(latSettled, id) & bitSettled) != 0,
					beaten:  (t.engine.LatticeValue(latBeaten, id) & bitRecordBeaten) != 0,
				}
			}
		case opWitness:
			witnesses = append(witnesses, liveEntry{name: tk.ConstKey, id: id, cid: cid})
			witnessClasses[cid] = append(witnessClasses[cid], tk.ConstKey)
		}
	}

	sort.Slice(targets, func(i, j int) bool { return targets[i].name < targets[j].name })
	sort.Slice(witnesses, func(i, j int) bool { return witnesses[i].name < witnesses[j].name })

	// Normalize equivalence classes deterministically.
	equivClasses := make([][]string, 0)
	for cid, members := range targetClasses {
		if len(members) >= 2 {
			sort.Strings(members)
			targetClasses[cid] = members
			equivClasses = append(equivClasses, members)
		}
	}
	sort.Slice(equivClasses, func(i, j int) bool {
		return equivClasses[i][0] < equivClasses[j][0]
	})

	witClasses := make([][]string, 0)
	for cid, members := range witnessClasses {
		if len(members) >= 2 {
			sort.Strings(members)
			witnessClasses[cid] = members
			witClasses = append(witClasses, members)
		}
	}
	sort.Slice(witClasses, func(i, j int) bool {
		return witClasses[i][0] < witClasses[j][0]
	})

	// Pass 2: Stratified negation evaluated strictly against Stratum-0 e-classes.
	openConj := make([]string, 0)
	settledConj := make([]string, 0)
	unbeatenRec := make([]string, 0)
	beatenRec := make([]string, 0)
	advisory := make([]string, 0)
	blocked := make([]BlockedTarget, 0)

	// Build deterministic reduction adjacency + base witness lookup only if proofs requested.
	var reducesAdj map[egglog.ClassID][]egglog.ClassID
	var settledWitnessClass map[egglog.ClassID]egglog.RawID
	var beatenWitnessClass map[egglog.ClassID]egglog.RawID
	if includeProofs {
		reducesAdj = make(map[egglog.ClassID][]egglog.ClassID)
		for _, fk := range t.engine.QueryFacts(relReducesTo) {
			ca := t.engine.Find(fk.Args[0])
			cb := t.engine.Find(fk.Args[1])
			if ca != egglog.InvalidClass && cb != egglog.InvalidClass && ca != cb {
				reducesAdj[ca] = append(reducesAdj[ca], cb)
			}
		}
		for ca, dsts := range reducesAdj {
			sort.Slice(dsts, func(i, j int) bool { return dsts[i] < dsts[j] })
			reducesAdj[ca] = slices.Compact(dsts)
		}
		settledWitnessClass = make(map[egglog.ClassID]egglog.RawID)
		beatenWitnessClass = make(map[egglog.ClassID]egglog.RawID)
		for s := range numShards {
			for _, cf := range t.shards[s] {
				if !cf.hasL {
					continue
				}
				cid := t.engine.Find(cf.lat.Target)
				if cid == egglog.InvalidClass {
					continue
				}
				if cf.lat.Lat == latSettled && (cf.lat.Bits&bitSettled) != 0 {
					if prev, ok := settledWitnessClass[cid]; !ok || t.formatTerm(cf.lat.Target) < t.formatTerm(prev) {
						settledWitnessClass[cid] = cf.lat.Target
					}
				}
				if cf.lat.Lat == latBeaten && (cf.lat.Bits&bitRecordBeaten) != 0 {
					if prev, ok := beatenWitnessClass[cid]; !ok || t.formatTerm(cf.lat.Target) < t.formatTerm(prev) {
						beatenWitnessClass[cid] = cf.lat.Target
					}
				}
			}
		}
	}

	// Find shortest deterministic reduction chain from startCID to a sink/root class.
	findReductionChain := func(startCID egglog.ClassID, wantSettled bool) []string {
		if len(reducesAdj[startCID]) == 0 {
			return nil
		}
		type node struct {
			cid  egglog.ClassID
			path []egglog.ClassID
		}
		visited := map[egglog.ClassID]bool{startCID: true}
		queue := []node{{cid: startCID, path: []egglog.ClassID{startCID}}}
		var bestPath []egglog.ClassID
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			if len(cur.path) > 1 {
				bestPath = cur.path
			}
			for _, nxt := range reducesAdj[cur.cid] {
				if visited[nxt] {
					continue
				}
				cs := classStates[nxt]
				if (wantSettled && !cs.settled) || (!wantSettled && !cs.beaten) {
					continue
				}
				visited[nxt] = true
				nextPath := append(append([]egglog.ClassID(nil), cur.path...), nxt)
				queue = append(queue, node{cid: nxt, path: nextPath})
			}
		}
		if len(bestPath) <= 1 {
			return nil
		}
		out := make([]string, 0, len(bestPath))
		for _, cid := range bestPath {
			if m := targetClasses[cid]; len(m) > 0 {
				out = append(out, m[0])
			}
		}
		return out
	}

	for _, te := range targets {
		name := te.name
		id := te.id
		cid := te.cid
		cs := classStates[cid]
		isActive := (cs.meta & bitActive) != 0
		isPub := (cs.meta & bitPublished) != 0
		isSettled := cs.settled
		isBeaten := cs.beaten
		isAdv := (cs.meta & bitAdvisory) != 0

		if isSettled {
			settledConj = append(settledConj, name)
		} else if isActive {
			// Stratum-1: conjecture_open(X) := active_conjecture(X) AND NOT settled(canon(X))
			openConj = append(openConj, name)
		}

		if isBeaten {
			beatenRec = append(beatenRec, name)
		} else if isPub {
			// Stratum-1: record_unbeaten(X) := published_record(X) AND NOT record_beaten(canon(X))
			unbeatenRec = append(unbeatenRec, name)
		}

		if isAdv {
			advisory = append(advisory, name)
		}

		if isSettled || isBeaten {
			reasons := make([]string, 0, 2)
			if isSettled {
				reasons = append(reasons, "settled")
			}
			if isBeaten {
				reasons = append(reasons, "record_beaten")
			}
			bt := BlockedTarget{
				TargetID:     name,
				Reasons:      reasons,
				ClassMembers: append([]string(nil), targetClasses[cid]...),
			}
			if includeProofs {
				if isSettled {
					bt.ReductionChain = findReductionChain(cid, true)
					if wID, ok := settledWitnessClass[cid]; ok && wID != id && t.engine.Connected(id, wID) {
						if dag, err := t.ExplainTargets(name, t.formatTerm(wID)); err == nil {
							bt.ProofDAG = dag
						}
					}
				} else if isBeaten {
					bt.ReductionChain = findReductionChain(cid, false)
					if wID, ok := beatenWitnessClass[cid]; ok && wID != id && t.engine.Connected(id, wID) {
						if dag, err := t.ExplainTargets(name, t.formatTerm(wID)); err == nil {
							bt.ProofDAG = dag
						}
					}
				}
			}
			blocked = append(blocked, bt)
		}
	}

	killedWit := make([]string, 0)
	for _, we := range witnesses {
		if (t.engine.LatticeValue(latMeta, we.id) & bitWitnessKilled) != 0 {
			killedWit = append(killedWit, we.name)
		}
	}

	var explains map[string]ProofDAGJSON
	if len(explainPairs) > 0 {
		explains = make(map[string]ProofDAGJSON, len(explainPairs))
		for _, pair := range explainPairs {
			key := pair[0] + "=" + pair[1]
			dag, err := t.ExplainTargets(pair[0], pair[1])
			if err == nil && dag != nil {
				explains[key] = *dag
			}
		}
	}

	elapsedMS := float64(time.Since(t0).Microseconds()) / 1000.0
	return TMSReport{
		OK:                 invOK,
		Version:            tmsVersion,
		DurationMS:         elapsedMS,
		Epoch:              t.engine.Epoch(),
		FactsLoaded:        t.factsLoaded,
		RetractionsApplied: t.retractCount,
		OpenConjectures:    openConj,
		SettledConjectures: settledConj,
		UnbeatenRecords:    unbeatenRec,
		BeatenRecords:      beatenRec,
		KilledWitnesses:    killedWit,
		AdvisoryReviews:    advisory,
		BlockedTargets:     blocked,
		EquivClasses:       equivClasses,
		WitnessClasses:     witClasses,
		Explains:           explains,
		EngineStats:        t.engine.Stats(),
		InvariantsOK:       invOK,
	}
}

// ParseTypedJSONL parses `rc ledger export-jsonl` rows (`_table: "runs"|"events"`)
// AND direct typed TMS fact rows (`_table: "tms_facts"` or explicit `"rel"`).
func ParseTypedJSONL(r io.Reader) ([]TypedFact, error) {
	scanner := bufio.NewScanner(r)
	// Allow long JSONL lines (e.g., payload_json / dna_json up to 4 MiB).
	scanner.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)

	var out []TypedFact
	lineNo := 0
	for scanner.Scan() {
		lineNo++
		line := strings.TrimSpace(scanner.Text())
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		var obj map[string]any
		if err := json.Unmarshal([]byte(line), &obj); err != nil {
			return nil, fmt.Errorf("line %d: invalid JSON: %w", lineNo, err)
		}
		table := getString(obj, "_table")
		switch table {
		case "runs":
			out = append(out, mapLedgerRunToFacts(obj, lineNo)...)
		case "events":
			out = append(out, mapLedgerEventToFacts(obj, lineNo)...)
		default:
			rel := getString(obj, "rel")
			if rel == "" {
				rel = getString(obj, "kind")
			}
			if rel == "" {
				return nil, fmt.Errorf("line %d: missing '_table' or 'rel'", lineNo)
			}
			factID := getString(obj, "fact_id")
			a := getString(obj, "a")
			if a == "" {
				a = getString(obj, "target_id")
			}
			if a == "" {
				a = getString(obj, "target_fact_id")
			}
			if a == "" {
				a = getString(obj, "witness_hash")
			}
			b := getString(obj, "b")
			if b == "" {
				b = getString(obj, "other_id")
			}
			if factID == "" {
				factID = fmt.Sprintf("rel:%d:%s:%s:%s", lineNo, rel, a, b)
			}
			out = append(out, TypedFact{
				FactID: factID,
				Rel:    rel,
				A:      a,
				B:      b,
				Source: getString(obj, "source"),
			})
		}
	}
	if err := scanner.Err(); err != nil {
		return nil, err
	}
	return out, nil
}

func getString(obj map[string]any, key string) string {
	v, ok := obj[key]
	if !ok || v == nil {
		return ""
	}
	s, ok := v.(string)
	if !ok {
		return ""
	}
	return strings.TrimSpace(s)
}

func mapLedgerRunToFacts(obj map[string]any, lineNo int) []TypedFact {
	runID := getString(obj, "run_id")
	if runID == "" {
		runID = fmt.Sprintf("line%d", lineNo)
	}
	target := getString(obj, "target_id")
	if target == "" {
		return nil
	}
	domain := getString(obj, "domain_family")
	verdict := getString(obj, "verdict")
	witnessHash := getString(obj, "witness_hash")

	var out []TypedFact
	switch verdict {
	case "KILLED_SETTLED":
		if domain == "conjecture" {
			out = append(out, TypedFact{
				FactID: "run:" + runID + ":active",
				Rel:    "active_conjecture",
				A:      target,
				Source: "ledger_runs",
			})
		}
		out = append(out, TypedFact{
			FactID: "run:" + runID + ":settled",
			Rel:    "settled",
			A:      target,
			Source: "ledger_runs",
		})
	case "RECORD":
		out = append(out, TypedFact{
			FactID: "run:" + runID + ":record",
			Rel:    "published_record",
			A:      target,
			Source: "ledger_runs",
		})
	case "LIVE", "HOLD", "KILLED", "KILLED_MIRAGE":
		if domain == "conjecture" {
			out = append(out, TypedFact{
				FactID: "run:" + runID + ":active",
				Rel:    "active_conjecture",
				A:      target,
				Source: "ledger_runs",
			})
		}
	}
	if witnessHash != "" {
		out = append(out, TypedFact{
			FactID: "run:" + runID + ":tw",
			Rel:    "target_witness",
			A:      target,
			B:      witnessHash,
			Source: "ledger_runs",
		})
		if verdict == "KILLED" || verdict == "KILLED_MIRAGE" {
			out = append(out, TypedFact{
				FactID: "run:" + runID + ":wk",
				Rel:    "witness_killed",
				A:      witnessHash,
				Source: "ledger_runs",
			})
		}
	}
	return out
}

func mapLedgerEventToFacts(obj map[string]any, lineNo int) []TypedFact {
	status := getString(obj, "status")
	if status != "" && status != "OPEN" {
		// ACKED or RESOLVED events do not assert live TMS premises.
		return nil
	}
	eventID := getString(obj, "event_id")
	if eventID == "" {
		eventID = fmt.Sprintf("ev%d", lineNo)
	}
	target := getString(obj, "target_id")
	if target == "" {
		return nil
	}
	evType := getString(obj, "event_type")
	switch evType {
	case "RECORD_BEATEN":
		return []TypedFact{{
			FactID: "event:" + eventID,
			Rel:    "record_beaten",
			A:      target,
			Source: "ledger_events",
		}}
	case "REVIEW_INVALIDATION":
		// Strictly advisory -- NEVER auto-settles a conjecture!
		return []TypedFact{{
			FactID: "event:" + eventID,
			Rel:    "advisory_review",
			A:      target,
			Source: "ledger_events",
		}}
	default:
		return nil
	}
}

func loadFactsFromPath(path string) ([]TypedFact, error) {
	if path == "" {
		return nil, nil
	}
	if path == "-" {
		return ParseTypedJSONL(os.Stdin)
	}
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	return ParseTypedJSONL(f)
}

func parseExplainPairs(raw string) [][2]string {
	if strings.TrimSpace(raw) == "" {
		return nil
	}
	var pairs [][2]string
	for _, part := range strings.Split(raw, ",") {
		part = strings.TrimSpace(part)
		if part == "" {
			continue
		}
		lhs, rhs, ok := strings.Cut(part, "=")
		if !ok {
			continue
		}
		lhs = strings.TrimSpace(lhs)
		rhs = strings.TrimSpace(rhs)
		if lhs != "" && rhs != "" {
			pairs = append(pairs, [2]string{lhs, rhs})
		}
	}
	return pairs
}

func parseCSV(raw string) []string {
	if strings.TrimSpace(raw) == "" {
		return nil
	}
	var out []string
	for _, p := range strings.Split(raw, ",") {
		p = strings.TrimSpace(p)
		if p != "" {
			out = append(out, p)
		}
	}
	return out
}

func writeJSON(w io.Writer, v any, pretty bool) error {
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	if pretty {
		enc.SetIndent("", "  ")
	}
	return enc.Encode(v)
}

func runEval(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("eval", flag.ContinueOnError)
	fs.SetOutput(stderr)
	inputPath := fs.String("input", "-", "Path to ledger/fact JSONL or '-' for stdin")
	relPath := fs.String("relations", "", "Optional extra typed relation JSONL file")
	retractCSV := fs.String("retract", "", "Comma-separated fact_ids to retract incrementally after load")
	explainCSV := fs.String("explain", "", "Comma-separated A=B target pairs for ProofDAG traces")
	noProofs := fs.Bool("no-proofs", false, "Skip ProofDAG/chain extraction for blocked targets")
	pretty := fs.Bool("pretty", false, "Pretty-print JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	t0 := time.Now()
	facts, err := loadFactsFromPath(*inputPath)
	if err != nil {
		fmt.Fprintf(stderr, "dred-tms eval: load input: %v\n", err)
		return 1
	}
	if *relPath != "" {
		extra, err := loadFactsFromPath(*relPath)
		if err != nil {
			fmt.Fprintf(stderr, "dred-tms eval: load relations: %v\n", err)
			return 1
		}
		facts = append(facts, extra...)
	}

	tms := NewTMSEngine(true)
	if err := tms.ApplyBatch(facts); err != nil {
		fmt.Fprintf(stderr, "dred-tms eval: apply: %v\n", err)
		return 1
	}
	for _, rid := range parseCSV(*retractCSV) {
		tms.RetractFact(rid)
	}

	rep := tms.Evaluate(parseExplainPairs(*explainCSV), !*noProofs)
	rep.DurationMS = float64(time.Since(t0).Microseconds()) / 1000.0
	if err := writeJSON(stdout, rep, *pretty); err != nil {
		fmt.Fprintf(stderr, "dred-tms eval: encode: %v\n", err)
		return 1
	}
	if !rep.OK {
		return 1
	}
	return 0
}

func runVerifyDiff(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("verify-diff", flag.ContinueOnError)
	fs.SetOutput(stderr)
	inputPath := fs.String("input", "-", "Path to ledger/fact JSONL or '-' for stdin")
	relPath := fs.String("relations", "", "Optional extra typed relation JSONL file")
	retractCSV := fs.String("retract", "", "Comma-separated fact_ids to retract incrementally")
	pretty := fs.Bool("pretty", false, "Pretty-print JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}

	facts, err := loadFactsFromPath(*inputPath)
	if err != nil {
		fmt.Fprintf(stderr, "dred-tms verify-diff: %v\n", err)
		return 1
	}
	if *relPath != "" {
		extra, err := loadFactsFromPath(*relPath)
		if err != nil {
			fmt.Fprintf(stderr, "dred-tms verify-diff: %v\n", err)
			return 1
		}
		facts = append(facts, extra...)
	}

	tms := NewTMSEngine(true)
	if err := tms.ApplyBatch(facts); err != nil {
		fmt.Fprintf(stderr, "dred-tms verify-diff: %v\n", err)
		return 1
	}
	for _, rid := range parseCSV(*retractCSV) {
		tms.RetractFact(rid)
	}
	incInv := tms.engine.CheckInvariants() == nil
	incRep := tms.Evaluate(nil, false)
	incRep.InvariantsOK = incInv

	// Force full rebuild from surviving base snapshots inside dred-egglog and compare.
	tms.engine.RebuildFromBase()
	rebInv := tms.engine.CheckInvariants() == nil
	rebRep := tms.Evaluate(nil, false)
	rebRep.InvariantsOK = rebInv

	parity := reportsEqualCore(incRep, rebRep) && incRep.InvariantsOK && rebRep.InvariantsOK
	out := map[string]any{
		"ok":                  parity,
		"invariants_ok":       incRep.InvariantsOK && rebRep.InvariantsOK,
		"facts_loaded":        incRep.FactsLoaded,
		"retractions_applied": incRep.RetractionsApplied,
		"open_conjectures":    len(incRep.OpenConjectures),
		"settled_conjectures": len(incRep.SettledConjectures),
		"unbeaten_records":    len(incRep.UnbeatenRecords),
		"beaten_records":      len(incRep.BeatenRecords),
	}
	if !parity {
		out["error"] = "incremental DRed-CC diverged from RebuildFromBase"
	}
	_ = writeJSON(stdout, out, *pretty)
	if !parity {
		return 1
	}
	return 0
}

func reportsEqualCore(a, b TMSReport) bool {
	return slices.Equal(a.OpenConjectures, b.OpenConjectures) &&
		slices.Equal(a.SettledConjectures, b.SettledConjectures) &&
		slices.Equal(a.UnbeatenRecords, b.UnbeatenRecords) &&
		slices.Equal(a.BeatenRecords, b.BeatenRecords) &&
		slices.Equal(a.KilledWitnesses, b.KilledWitnesses) &&
		slices.Equal(a.AdvisoryReviews, b.AdvisoryReviews) &&
		equalStringMatrix(a.EquivClasses, b.EquivClasses) &&
		equalStringMatrix(a.WitnessClasses, b.WitnessClasses)
}

func equalStringMatrix(a, b [][]string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !slices.Equal(a[i], b[i]) {
			return false
		}
	}
	return true
}

func runCLI(args []string, stdout, stderr io.Writer) int {
	if len(args) == 0 {
		fmt.Fprintln(stderr, "usage: dred-tms <eval|verify-diff|version> [flags]")
		return 2
	}
	switch args[0] {
	case "eval":
		return runEval(args[1:], stdout, stderr)
	case "verify-diff":
		return runVerifyDiff(args[1:], stdout, stderr)
	case "version":
		fmt.Fprintf(stdout, "dred-tms %s\n", tmsVersion)
		return 0
	default:
		fmt.Fprintf(stderr, "dred-tms: unknown subcommand %q (expected eval|verify-diff|version)\n", args[0])
		return 2
	}
}

func main() {
	os.Exit(runCLI(os.Args[1:], os.Stdout, os.Stderr))
}
