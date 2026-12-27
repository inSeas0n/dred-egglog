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
	"cmp"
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

const (
	numShards = 16

	cfTermOnly uint8 = 0
	cfUnion    uint8 = 1
	cfFact     uint8 = 2
	cfLat      uint8 = 3
)

// compiledFact is a compact, strictly pointer-free (noscan) 20-byte representation of one typed EDB fact.
type compiledFact struct {
	a, b     egglog.RawID
	stA, stB egglog.RawID
	kind     uint8
	relOrLat uint8
	bits     uint8
	hasB     bool
}

type shardCounts struct {
	nTermOnly int
	nUnion    int
	nFact     int
	nLat      int
	nHasB     int
	nTermHasB int
}

// TMSEngine wraps *egglog.Engine with typed research-layer EDB management and
// 2-pass stratified negation. Facts are sharded across 16 deterministic FileIDs
// using flat pointer-free entry slices + a single packed index map so snapshot
// building scans contiguous memory with zero map iteration and single-fact
// retractions hit dred-egglog's single-file fast path cleanly.
type TMSEngine struct {
	engine           *egglog.Engine
	factIndex        map[string]uint32 // packs (shard << 24) | entryIdx
	shardKeys        [numShards][]string
	shardEntries     [numShards][]compiledFact
	shardStats       [numShards]shardCounts
	factsLoaded      int
	retractCount     int
	enableStatusCong bool // when true, intern status(X)/witness_of(W) for congruence witnesses
}

// NewTMSEngine constructs a fresh Stratum-0 DRed-CC TMS engine with all
// monotone equational and reduction rules registered.
func NewTMSEngine(enableStatusCong bool) *TMSEngine {
	e := egglog.NewEngine(egglog.Config{})
	registerTMSRules(e)
	return &TMSEngine{
		engine:           e,
		factIndex:        make(map[string]uint32),
		enableStatusCong: enableStatusCong,
	}
}

func packShardIdx(s, idx int) uint32 {
	return (uint32(s) << 24) | uint32(idx)
}

func unpackShardIdx(v uint32) (int, int) {
	return int(v >> 24), int(v & 0x00FFFFFF)
}

func addShardStat(st *shardCounts, cf compiledFact, delta int) {
	if cf.hasB {
		st.nHasB += delta
	}
	switch cf.kind {
	case cfTermOnly:
		st.nTermOnly += delta
		if cf.hasB {
			st.nTermHasB += delta
		}
	case cfUnion:
		st.nUnion += delta
	case cfFact:
		st.nFact += delta
	case cfLat:
		st.nLat += delta
	}
}

func (t *TMSEngine) upsertShard(s int, fidKey string, cf compiledFact) {
	if packed, ok := t.factIndex[fidKey]; ok {
		oldS, idx := unpackShardIdx(packed)
		old := t.shardEntries[oldS][idx]
		addShardStat(&t.shardStats[oldS], old, -1)
		t.shardEntries[oldS][idx] = cf
		addShardStat(&t.shardStats[oldS], cf, +1)
		return
	}
	idx := len(t.shardEntries[s])
	t.factIndex[fidKey] = packShardIdx(s, idx)
	t.shardKeys[s] = append(t.shardKeys[s], fidKey)
	t.shardEntries[s] = append(t.shardEntries[s], cf)
	addShardStat(&t.shardStats[s], cf, +1)
}

func (t *TMSEngine) deleteShard(factID string) (int, bool) {
	packed, ok := t.factIndex[factID]
	if !ok {
		return 0, false
	}
	s, idx := unpackShardIdx(packed)
	old := t.shardEntries[s][idx]
	addShardStat(&t.shardStats[s], old, -1)
	delete(t.factIndex, factID)

	last := len(t.shardEntries[s]) - 1
	if idx != last {
		lastKey := t.shardKeys[s][last]
		t.shardKeys[s][idx] = lastKey
		t.shardEntries[s][idx] = t.shardEntries[s][last]
		t.factIndex[lastKey] = packShardIdx(s, idx)
	}
	t.shardKeys[s][last] = ""
	t.shardKeys[s] = t.shardKeys[s][:last]
	t.shardEntries[s] = t.shardEntries[s][:last]
	return s, true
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

func (t *TMSEngine) compileFact(f TypedFact) (compiledFact, error) {
	cf := compiledFact{
		a:   egglog.InvalidRaw,
		b:   egglog.InvalidRaw,
		stA: egglog.InvalidRaw,
		stB: egglog.InvalidRaw,
	}
	internTarget := func(name string) (egglog.RawID, egglog.RawID) {
		id := t.engine.InternConst(opTarget, name)
		st := egglog.InvalidRaw
		if t.enableStatusCong {
			st = t.engine.InternApp(opStatusTerm, id)
		}
		return id, st
	}
	internWitness := func(name string) (egglog.RawID, egglog.RawID) {
		id := t.engine.InternConst(opWitness, name)
		w := egglog.InvalidRaw
		if t.enableStatusCong {
			w = t.engine.InternApp(opWitnessOf, id)
		}
		return id, w
	}

	a := strings.TrimSpace(f.A)
	b := strings.TrimSpace(f.B)
	switch f.Rel {
	case "active_conjecture":
		if a == "" {
			return cf, errors.New("active_conjecture requires non-empty 'a'")
		}
		cf.a, cf.stA = internTarget(a)
		cf.kind = cfLat
		cf.relOrLat = uint8(latMeta)
		cf.bits = uint8(bitActive)
	case "published_record":
		if a == "" {
			return cf, errors.New("published_record requires non-empty 'a'")
		}
		cf.a, cf.stA = internTarget(a)
		cf.kind = cfLat
		cf.relOrLat = uint8(latMeta)
		cf.bits = uint8(bitPublished)
	case "settled":
		if a == "" {
			return cf, errors.New("settled requires non-empty 'a'")
		}
		cf.a, cf.stA = internTarget(a)
		cf.kind = cfLat
		cf.relOrLat = uint8(latSettled)
		cf.bits = uint8(bitSettled)
	case "record_beaten":
		if a == "" {
			return cf, errors.New("record_beaten requires non-empty 'a'")
		}
		cf.a, cf.stA = internTarget(a)
		cf.kind = cfLat
		cf.relOrLat = uint8(latBeaten)
		cf.bits = uint8(bitRecordBeaten)
	case "advisory_review":
		if a == "" {
			return cf, errors.New("advisory_review requires non-empty 'a'")
		}
		cf.a, cf.stA = internTarget(a)
		cf.kind = cfLat
		cf.relOrLat = uint8(latMeta)
		cf.bits = uint8(bitAdvisory)
	case "equiv_conjecture":
		if a == "" || b == "" {
			return cf, errors.New("equiv_conjecture requires non-empty 'a' and 'b'")
		}
		cf.a, cf.stA = internTarget(a)
		cf.b, cf.stB = internTarget(b)
		cf.hasB = true
		if cf.a != cf.b {
			cf.kind = cfUnion
		} else {
			cf.kind = cfTermOnly
		}
	case "reduces_to":
		if a == "" || b == "" {
			return cf, errors.New("reduces_to requires non-empty 'a' and 'b'")
		}
		cf.a, cf.stA = internTarget(a)
		cf.b, cf.stB = internTarget(b)
		cf.hasB = true
		cf.kind = cfFact
		cf.relOrLat = uint8(relReducesTo)
	case "isomorphic_witness":
		if a == "" || b == "" {
			return cf, errors.New("isomorphic_witness requires non-empty 'a' and 'b'")
		}
		cf.a, cf.stA = internWitness(a)
		cf.b, cf.stB = internWitness(b)
		cf.hasB = true
		if cf.a != cf.b {
			cf.kind = cfUnion
		} else {
			cf.kind = cfTermOnly
		}
	case "witness_killed":
		if a == "" {
			return cf, errors.New("witness_killed requires non-empty 'a'")
		}
		cf.a, cf.stA = internWitness(a)
		cf.kind = cfLat
		cf.relOrLat = uint8(latMeta)
		cf.bits = uint8(bitWitnessKilled)
	case "target_witness":
		if a == "" || b == "" {
			return cf, errors.New("target_witness requires non-empty 'a' and 'b'")
		}
		cf.a, cf.stA = internTarget(a)
		cf.b, cf.stB = internWitness(b)
		cf.hasB = true
		cf.kind = cfFact
		cf.relOrLat = uint8(relTargetWitness)
	default:
		return cf, fmt.Errorf("unsupported typed relation %q", f.Rel)
	}
	return cf, nil
}

func (t *TMSEngine) shardTermCount(s int) int {
	st := t.shardStats[s]
	if t.enableStatusCong {
		return 2*len(t.shardEntries[s]) + 2*st.nHasB
	}
	return st.nTermOnly + st.nTermHasB
}

func (t *TMSEngine) buildShardSnapshotInto(
	s int,
	termsSlab *[]egglog.RawID,
	unionsSlab *[]egglog.UnionPair,
	factsSlab *[]egglog.FactKey,
	latsSlab *[]egglog.LatticeContrib,
) egglog.FileSnapshot {
	entries := t.shardEntries[s]
	t0 := len(*termsSlab)
	u0 := len(*unionsSlab)
	f0 := len(*factsSlab)
	l0 := len(*latsSlab)
	for i := range entries {
		cf := entries[i]
		if t.enableStatusCong {
			*termsSlab = append(*termsSlab, cf.a, cf.stA)
			if cf.hasB {
				*termsSlab = append(*termsSlab, cf.b, cf.stB)
			}
		} else if cf.kind == cfTermOnly {
			*termsSlab = append(*termsSlab, cf.a)
			if cf.hasB {
				*termsSlab = append(*termsSlab, cf.b)
			}
		}
		switch cf.kind {
		case cfUnion:
			*unionsSlab = append(*unionsSlab, egglog.UnionPair{A: cf.a, B: cf.b})
		case cfFact:
			*factsSlab = append(*factsSlab, egglog.FactKey{
				Rel:   egglog.RelID(cf.relOrLat),
				Arity: 2,
				Args:  [egglog.MaxTermArity]egglog.RawID{cf.a, cf.b},
			})
		case cfLat:
			*latsSlab = append(*latsSlab, egglog.LatticeContrib{
				Lat:    egglog.LatID(cf.relOrLat),
				Target: cf.a,
				Bits:   uint64(cf.bits),
			})
		}
	}
	var snap egglog.FileSnapshot
	if t1 := len(*termsSlab); t1 > t0 {
		snap.Terms = (*termsSlab)[t0:t1:t1]
	}
	if u1 := len(*unionsSlab); u1 > u0 {
		snap.Unions = (*unionsSlab)[u0:u1:u1]
	}
	if f1 := len(*factsSlab); f1 > f0 {
		snap.Facts = (*factsSlab)[f0:f1:f1]
	}
	if l1 := len(*latsSlab); l1 > l0 {
		snap.Lattices = (*latsSlab)[l0:l1:l1]
	}
	return snap
}

func (t *TMSEngine) buildShardSnapshot(s int) egglog.FileSnapshot {
	st := t.shardStats[s]
	var termsSlab []egglog.RawID
	var unionsSlab []egglog.UnionPair
	var factsSlab []egglog.FactKey
	var latsSlab []egglog.LatticeContrib
	if nTerms := t.shardTermCount(s); nTerms > 0 {
		termsSlab = make([]egglog.RawID, 0, nTerms)
	}
	if st.nUnion > 0 {
		unionsSlab = make([]egglog.UnionPair, 0, st.nUnion)
	}
	if st.nFact > 0 {
		factsSlab = make([]egglog.FactKey, 0, st.nFact)
	}
	if st.nLat > 0 {
		latsSlab = make([]egglog.LatticeContrib, 0, st.nLat)
	}
	return t.buildShardSnapshotInto(s, &termsSlab, &unionsSlab, &factsSlab, &latsSlab)
}

func (t *TMSEngine) flushShards(dirty *[numShards]bool) {
	var removed []egglog.FileID
	var totTerms, totUnions, totFacts, totLats, numUpdated int
	for s := range numShards {
		if !dirty[s] {
			continue
		}
		if len(t.shardEntries[s]) == 0 {
			removed = append(removed, egglog.FileID(s+1))
			dirty[s] = false
			continue
		}
		numUpdated++
		totTerms += t.shardTermCount(s)
		totUnions += t.shardStats[s].nUnion
		totFacts += t.shardStats[s].nFact
		totLats += t.shardStats[s].nLat
	}
	var updated map[egglog.FileID]egglog.FileSnapshot
	if numUpdated > 0 {
		updated = make(map[egglog.FileID]egglog.FileSnapshot, numUpdated)
		var termsSlab []egglog.RawID
		var unionsSlab []egglog.UnionPair
		var factsSlab []egglog.FactKey
		var latsSlab []egglog.LatticeContrib
		if totTerms > 0 {
			termsSlab = make([]egglog.RawID, 0, totTerms)
		}
		if totUnions > 0 {
			unionsSlab = make([]egglog.UnionPair, 0, totUnions)
		}
		if totFacts > 0 {
			factsSlab = make([]egglog.FactKey, 0, totFacts)
		}
		if totLats > 0 {
			latsSlab = make([]egglog.LatticeContrib, 0, totLats)
		}
		for s := range numShards {
			if !dirty[s] {
				continue
			}
			dirty[s] = false
			updated[egglog.FileID(s+1)] = t.buildShardSnapshotInto(s, &termsSlab, &unionsSlab, &factsSlab, &latsSlab)
		}
	}
	if len(removed) > 0 || len(updated) > 0 {
		t.engine.ApplyFileEdits(removed, updated)
	}
}

// ApplyBatch atomically inserts a batch of typed assertions and retractions in
// strict stream order, coalescing across 16 deterministic FileID shards.
func (t *TMSEngine) ApplyBatch(facts []TypedFact) error {
	if t.factsLoaded == 0 && len(facts) >= 256 {
		if len(t.factIndex) == 0 {
			t.factIndex = make(map[string]uint32, len(facts))
		}
		perShard := (len(facts)+numShards-1)/numShards + 24
		keySlab := make([]string, perShard*numShards)
		entrySlab := make([]compiledFact, perShard*numShards)
		for s := range numShards {
			if len(t.shardEntries[s]) == 0 {
				off := s * perShard
				t.shardKeys[s] = keySlab[off : off : off+perShard]
				t.shardEntries[s] = entrySlab[off : off : off+perShard]
			}
		}
		estTerms := len(facts)/2 + 64
		if t.enableStatusCong {
			estTerms = len(facts) + 64
		}
		t.engine.ReserveTerms(estTerms)
	}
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
		t.upsertShard(s, fidKey, cf)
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
	t.upsertShard(s, fidKey, cf)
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
	s, ok := t.deleteShard(factID)
	if !ok {
		return false
	}
	t.retractCount++
	fid := egglog.FileID(s + 1)
	if len(t.shardEntries[s]) == 0 {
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
	var witnesses []liveEntry
	var maxTargetCID egglog.ClassID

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
			if cid > maxTargetCID {
				maxTargetCID = cid
			}
		case opWitness:
			witnesses = append(witnesses, liveEntry{name: tk.ConstKey, id: id, cid: cid})
		}
	}

	slices.SortFunc(targets, func(a, b liveEntry) int { return cmp.Compare(a.name, b.name) })
	slices.SortFunc(witnesses, func(a, b liveEntry) int { return cmp.Compare(a.name, b.name) })

	// Noscan per-class state using a flat dense slice whenever ClassIDs are compact (zero hashing
	// and zero per-class []string allocations via one contiguous equivSlab).
	type classState struct {
		firstIdx int32
		multiOff int32
		multiCur int32
		count    uint32
		meta     uint8
		settled  bool
		beaten   bool
	}
	useDense := len(targets) > 0 && uint64(maxTargetCID) <= uint64(len(targets))*4+4096
	var denseStates []classState
	var sparseStates map[egglog.ClassID]classState
	if useDense {
		denseStates = make([]classState, int(maxTargetCID)+1)
	} else if len(targets) > 0 {
		sparseStates = make(map[egglog.ClassID]classState, len(targets))
	}
	getCS := func(cid egglog.ClassID) (classState, bool) {
		if useDense {
			if int(cid) < len(denseStates) && denseStates[cid].count > 0 {
				return denseStates[cid], true
			}
			return classState{}, false
		}
		cs, ok := sparseStates[cid]
		return cs, ok
	}

	var multiCIDs []egglog.ClassID
	var nOpen, nSettled, nUnbeaten, nBeaten, nAdv, nBlocked, totalReasons int

	for i, te := range targets {
		cs, seen := getCS(te.cid)
		if !seen {
			lats := t.engine.ClassLattices(te.cid)
			cs = classState{
				meta:     uint8(lats[latMeta]),
				firstIdx: int32(i),
				count:    1,
				settled:  (lats[latSettled] & bitSettled) != 0,
				beaten:   (lats[latBeaten] & bitRecordBeaten) != 0,
			}
		} else {
			if cs.count == 1 {
				multiCIDs = append(multiCIDs, te.cid)
			}
			cs.count++
		}
		if useDense {
			denseStates[te.cid] = cs
		} else {
			sparseStates[te.cid] = cs
		}

		if cs.settled {
			nSettled++
		} else if (uint64(cs.meta) & bitActive) != 0 {
			nOpen++
		}
		if cs.beaten {
			nBeaten++
		} else if (uint64(cs.meta) & bitPublished) != 0 {
			nUnbeaten++
		}
		if (uint64(cs.meta) & bitAdvisory) != 0 {
			nAdv++
		}
		if cs.settled || cs.beaten {
			nBlocked++
			if cs.settled {
				totalReasons++
			}
			if cs.beaten {
				totalReasons++
			}
		}
	}

	// Build all multi-member equivalence classes in one contiguous slab (zero per-class slice allocs).
	var equivSlab []string
	equivClasses := make([][]string, 0, len(multiCIDs))
	if len(multiCIDs) > 0 {
		slices.SortFunc(multiCIDs, func(a, b egglog.ClassID) int {
			ca, _ := getCS(a)
			cb, _ := getCS(b)
			return cmp.Compare(ca.firstIdx, cb.firstIdx)
		})
		totalMulti := 0
		for _, cid := range multiCIDs {
			cs, _ := getCS(cid)
			cs.multiOff = int32(totalMulti)
			cs.multiCur = int32(totalMulti)
			totalMulti += int(cs.count)
			if useDense {
				denseStates[cid] = cs
			} else {
				sparseStates[cid] = cs
			}
		}
		equivSlab = make([]string, totalMulti)
		for _, te := range targets {
			cs, _ := getCS(te.cid)
			if cs.count > 1 {
				equivSlab[cs.multiCur] = te.name
				cs.multiCur++
				if useDense {
					denseStates[te.cid] = cs
				} else {
					sparseStates[te.cid] = cs
				}
			}
		}
		for _, cid := range multiCIDs {
			cs, _ := getCS(cid)
			end := cs.multiOff + int32(cs.count)
			equivClasses = append(equivClasses, equivSlab[cs.multiOff:end:end])
		}
	}

	var multiWit map[egglog.ClassID][]string
	if len(witnesses) > 0 {
		firstWit := make(map[egglog.ClassID]int32, len(witnesses))
		for i, we := range witnesses {
			if firstIdx, seen := firstWit[we.cid]; !seen {
				firstWit[we.cid] = int32(i)
			} else {
				if multiWit == nil {
					multiWit = make(map[egglog.ClassID][]string)
				}
				if m, ok := multiWit[we.cid]; !ok {
					multiWit[we.cid] = []string{witnesses[firstIdx].name, we.name}
				} else {
					multiWit[we.cid] = append(m, we.name)
				}
			}
		}
	}
	witClasses := make([][]string, 0, len(multiWit))
	for _, members := range multiWit {
		witClasses = append(witClasses, members)
	}
	slices.SortFunc(witClasses, func(a, b []string) int { return cmp.Compare(a[0], b[0]) })

	// Pass 2: Stratified negation evaluated strictly against Stratum-0 e-classes.
	openConj := make([]string, 0, nOpen)
	settledConj := make([]string, 0, nSettled)
	unbeatenRec := make([]string, 0, nUnbeaten)
	beatenRec := make([]string, 0, nBeaten)
	advisory := make([]string, 0, nAdv)
	blocked := make([]BlockedTarget, 0, nBlocked)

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
			slices.Sort(dsts)
			reducesAdj[ca] = slices.Compact(dsts)
		}
		settledWitnessClass = make(map[egglog.ClassID]egglog.RawID)
		beatenWitnessClass = make(map[egglog.ClassID]egglog.RawID)
		for s := range numShards {
			entries := t.shardEntries[s]
			for i := range entries {
				cf := entries[i]
				if cf.kind != cfLat {
					continue
				}
				cid := t.engine.Find(cf.a)
				if cid == egglog.InvalidClass {
					continue
				}
				lat := egglog.LatID(cf.relOrLat)
				bits := uint64(cf.bits)
				if lat == latSettled && (bits&bitSettled) != 0 {
					if prev, ok := settledWitnessClass[cid]; !ok || t.formatTerm(cf.a) < t.formatTerm(prev) {
						settledWitnessClass[cid] = cf.a
					}
				}
				if lat == latBeaten && (bits&bitRecordBeaten) != 0 {
					if prev, ok := beatenWitnessClass[cid]; !ok || t.formatTerm(cf.a) < t.formatTerm(prev) {
						beatenWitnessClass[cid] = cf.a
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
				cs, _ := getCS(nxt)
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
			if cs, ok := getCS(cid); ok && cs.count > 0 {
				out = append(out, targets[cs.firstIdx].name)
			}
		}
		return out
	}

	// Pre-size single contiguous slabs for BlockedTarget Reasons and ClassMembers (2 allocs instead of 2*nBlocked).
	var reasonSlab []string
	var memberSlab []string
	if nBlocked > 0 {
		reasonSlab = make([]string, 0, totalReasons)
		totalMembers := 0
		if useDense {
			for i := range denseStates {
				cs := denseStates[i]
				if cs.count > 0 && (cs.settled || cs.beaten) {
					totalMembers += int(cs.count) * int(cs.count)
				}
			}
		} else {
			for _, cs := range sparseStates {
				if cs.settled || cs.beaten {
					totalMembers += int(cs.count) * int(cs.count)
				}
			}
		}
		memberSlab = make([]string, 0, totalMembers)
	}

	for _, te := range targets {
		name := te.name
		id := te.id
		cid := te.cid
		cs, _ := getCS(cid)
		isActive := (uint64(cs.meta) & bitActive) != 0
		isPub := (uint64(cs.meta) & bitPublished) != 0
		isSettled := cs.settled
		isBeaten := cs.beaten
		isAdv := (uint64(cs.meta) & bitAdvisory) != 0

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
			rStart := len(reasonSlab)
			if isSettled {
				reasonSlab = append(reasonSlab, "settled")
			}
			if isBeaten {
				reasonSlab = append(reasonSlab, "record_beaten")
			}
			rEnd := len(reasonSlab)
			reasons := reasonSlab[rStart:rEnd:rEnd]

			mStart := len(memberSlab)
			if cs.count == 1 {
				memberSlab = append(memberSlab, name)
			} else {
				memberSlab = append(memberSlab, equivSlab[cs.multiOff:cs.multiOff+int32(cs.count)]...)
			}
			mEnd := len(memberSlab)
			members := memberSlab[mStart:mEnd:mEnd]

			bt := BlockedTarget{
				TargetID:     name,
				Reasons:      reasons,
				ClassMembers: members,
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
		if (t.engine.ClassLattices(we.cid)[latMeta] & bitWitnessKilled) != 0 {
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
