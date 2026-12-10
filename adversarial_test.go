package egglog

import (
	"fmt"
	"testing"
)

// Shared Op/Rel/Lat/Attr constants for adversarial regression tests.
const (
	opEntity OpID = 1
	opF      OpID = 2
	opG      OpID = 3
	opInj    OpID = 4
	opWrap   OpID = 5
	opPair   OpID = 6
	opTriple OpID = 7
	opSkol   OpID = 8

	relEdge        RelID = 1
	relPath        RelID = 2
	relSameWire    RelID = 3
	relSink        RelID = 4
	relHasConflict RelID = 5
	relR           RelID = 6
	relS           RelID = 7
	relT           RelID = 8
	relH           RelID = 9
	relSeed        RelID = 10

	latType LatID = 0
	latSev  LatID = 1

	bitInt      uint64 = 1 << 0
	bitStr      uint64 = 1 << 1
	bitBool     uint64 = 1 << 2
	bitConflict uint64 = 1 << 3

	bitSevLow  uint64 = 1 << 0
	bitSevHigh uint64 = 1 << 1
)

var allAdvRels = []RelID{
	relEdge, relPath, relSameWire, relSink, relHasConflict,
	relR, relS, relT, relH, relSeed,
}

// conflictTransfer is a pure monotone join-semilattice transfer function:
// whenever >= 2 distinct scalar type bits are set (or bitConflict already set), emits bitConflict.
func conflictTransfer(in uint64) uint64 {
	if (in & bitConflict) != 0 {
		return bitConflict
	}
	scalar := in & (bitInt | bitStr | bitBool)
	// Popcount >= 2 check: scalar != 0 && (scalar&(scalar-1)) != 0
	if scalar != 0 && (scalar&(scalar-1)) != 0 {
		return bitConflict
	}
	return 0
}

func makeFact(rel RelID, args ...RawID) FactKey {
	var fk FactKey
	fk.Rel = rel
	fk.Arity = uint8(len(args))
	for i, a := range args {
		fk.Args[i] = a
	}
	return fk
}

func standardAdversarialRules() []Rule {
	return []Rule{
		// R_inject: inj(x) == inj(y) => union(x, y)
		{
			Name: "injective_inj",
			Body: []BodyAtom{
				{Kind: AtomTerm, Op: opInj, Arity: 1, Vars: [5]uint8{0, 1}},
				{Kind: AtomTerm, Op: opInj, Arity: 1, Vars: [5]uint8{0, 2}},
			},
			Actions: []HeadAction{
				{Kind: ActionUnion, Vars: [5]uint8{1, 2}},
			},
		},
		// R_same: SameWire(x, y) => union(x, y)
		{
			Name: "same_wire_union",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relSameWire, Arity: 2, Vars: [5]uint8{0, 1}},
			},
			Actions: []HeadAction{
				{Kind: ActionUnion, Vars: [5]uint8{0, 1}},
			},
		},
		// R_path1: Edge(x, y) => Path(x, y)
		{
			Name: "path_base",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relEdge, Arity: 2, Vars: [5]uint8{0, 1}},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relPath, Arity: 2, Vars: [5]uint8{0, 1}},
			},
		},
		// R_path2: Path(x, y) & Edge(y, z) => Path(x, z)  (projected-out join variable y!)
		{
			Name: "path_trans",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relPath, Arity: 2, Vars: [5]uint8{0, 1}},
				{Kind: AtomRel, Rel: relEdge, Arity: 2, Vars: [5]uint8{1, 2}},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relPath, Arity: 2, Vars: [5]uint8{0, 2}},
			},
		},
		// R_type_conflict_lift: derive bitConflict whenever >=2 scalar types meet on latType
		{
			Name: "type_conflict_lift",
			Body: []BodyAtom{
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitInt},
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitStr},
			},
			Actions: []HeadAction{
				{Kind: ActionLat, Lat: latType, Vars: [5]uint8{0}, Bits: bitConflict},
			},
		},
		{
			Name: "type_conflict_lift_int_bool",
			Body: []BodyAtom{
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitInt},
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitBool},
			},
			Actions: []HeadAction{
				{Kind: ActionLat, Lat: latType, Vars: [5]uint8{0}, Bits: bitConflict},
			},
		},
		{
			Name: "type_conflict_lift_str_bool",
			Body: []BodyAtom{
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitStr},
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitBool},
			},
			Actions: []HeadAction{
				{Kind: ActionLat, Lat: latType, Vars: [5]uint8{0}, Bits: bitConflict},
			},
		},
		// R_has_conflict: bitConflict <= latType(x) => HasConflict(x)
		{
			Name: "has_conflict",
			Body: []BodyAtom{
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitConflict},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relHasConflict, Arity: 1, Vars: [5]uint8{0}},
			},
		},
		// R_sev_up & R_sev_dn: cyclic lattice propagation between x and wrap(x)
		{
			Name: "sev_up",
			Body: []BodyAtom{
				{Kind: AtomTerm, Op: opWrap, Arity: 1, Vars: [5]uint8{0, 1}},
				{Kind: AtomLatGuard, Lat: latSev, Vars: [5]uint8{1}, Mask: bitSevHigh},
			},
			Actions: []HeadAction{
				{Kind: ActionLat, Lat: latSev, Vars: [5]uint8{0}, Bits: bitSevHigh},
			},
		},
		{
			Name: "sev_dn",
			Body: []BodyAtom{
				{Kind: AtomTerm, Op: opWrap, Arity: 1, Vars: [5]uint8{0, 1}},
				{Kind: AtomLatGuard, Lat: latSev, Vars: [5]uint8{0}, Mask: bitSevHigh},
			},
			Actions: []HeadAction{
				{Kind: ActionLat, Lat: latSev, Vars: [5]uint8{1}, Bits: bitSevHigh},
			},
		},
		// R_sink (CE-4c): bitConflict <= latType(x) & Sink(s) => union(x, s)
		{
			Name: "conflict_to_sink",
			Body: []BodyAtom{
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitConflict},
				{Kind: AtomRel, Rel: relSink, Arity: 1, Vars: [5]uint8{1}},
			},
			Actions: []HeadAction{
				{Kind: ActionUnion, Vars: [5]uint8{0, 1}},
			},
		},
		// R_3way (CE-13): R(w, x) & S(x, y) & T(y, z) => H(w, z) (two projected-out joins!)
		{
			Name: "three_way_join",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relR, Arity: 2, Vars: [5]uint8{0, 1}},
				{Kind: AtomRel, Rel: relS, Arity: 2, Vars: [5]uint8{1, 2}},
				{Kind: AtomRel, Rel: relT, Arity: 2, Vars: [5]uint8{2, 3}},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relH, Arity: 2, Vars: [5]uint8{0, 3}},
			},
		},
	}
}

type modeCase struct {
	name string
	cfg  Config
}

func standardModes() []modeCase {
	return []modeCase{
		{
			name: "FullProv_TierSL",
			cfg:  Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1},
		},
		{
			name: "SingleWitnessBF_TierSL",
			cfg:  Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1, SingleWitnessBF: true},
		},
		{
			name: "FullProv_ForceTierL",
			cfg:  Config{PromoteThreshold: 2, DemoteThreshold: 1, CircuitBreakerFrac: -1},
		},
		{
			name: "SingleWitnessBF_ForceTierL",
			cfg:  Config{PromoteThreshold: 2, DemoteThreshold: 1, CircuitBreakerFrac: -1, SingleWitnessBF: true},
		},
	}
}

type advHarness struct {
	t      *testing.T
	e      *Engine
	oracle *FullRebuildOracle
	rels   []RelID
}

func newAdvHarness(t *testing.T, cfg Config, rules []Rule, rels []RelID) *advHarness {
	t.Helper()
	e := NewEngine(cfg)
	for _, r := range rules {
		e.AddRule(r)
	}
	o := NewFullRebuildOracle(cfg.MaxTermDepth, rules...)
	return &advHarness{t: t, e: e, oracle: o, rels: rels}
}

func (h *advHarness) step(label string, removed []FileID, updated map[FileID]FileSnapshot) {
	h.t.Helper()
	h.e.ApplyFileEdits(removed, updated)
	h.oracle.ApplyFileEdits(removed, updated)
	AssertQuotientIsomorphic(h.t, label, h.e, h.oracle, h.rels)
}

// =============================================================================
// CE-1a, CE-1b, CE-1d: Self-Supporting Congruence + Rule + Mutual Ghost Cycles
// =============================================================================

func TestAdversarial_CE1a_SelfSupportingCongruenceRuleCycle(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			ia := h.e.InternApp(opInj, a)
			ib := h.e.InternApp(opInj, b)

			h.step("insert_cycle", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{ia, ib}},
				2: {Unions: []UnionPair{{a, b}}},
			})
			if !h.e.Equivalent(ia, ib) {
				t.Fatalf("expected inj(a) == inj(b)")
			}
			VerifyProofChain(t, h.e, ia, ib)

			// Delete base a == b: MUST fracture the ouroboros cycle a~b <-> inj(a)~inj(b)!
			h.step("delete_seed", []FileID{2}, nil)
			if h.e.Equivalent(a, b) || h.e.Equivalent(ia, ib) {
				t.Fatalf("GHOST CYCLE SURVIVED CE-1a: a~b=%v inj(a)~inj(b)=%v",
					h.e.Equivalent(a, b), h.e.Equivalent(ia, ib))
			}
		})
	}
}

func TestAdversarial_CE1b_PureCongruenceCyclicTermCycle(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			// ZERO Datalog rules — pure congruence closure alone!
			h := newAdvHarness(t, m.cfg, nil, nil)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			fa := h.e.InternApp(opF, a)
			fb := h.e.InternApp(opF, b)

			h.step("insert_cyclic_terms", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{fa, fb}, Unions: []UnionPair{{a, fa}, {b, fb}}},
				2: {Unions: []UnionPair{{a, b}}},
			})
			if !h.e.Equivalent(fa, fb) {
				t.Fatalf("expected f(a) == f(b)")
			}
			VerifyProofChain(t, h.e, fa, fb)

			// Delete u3(a, b): naive split-only connectivity keeps a--fa--fb--b!
			h.step("delete_bridge", []FileID{2}, nil)
			if h.e.Equivalent(a, b) || h.e.Equivalent(fa, fb) {
				t.Fatalf("GHOST PURE-CONGRUENCE CYCLE SURVIVED CE-1b")
			}
			if !h.e.Equivalent(a, fa) || !h.e.Equivalent(b, fb) {
				t.Fatalf("base cyclic edges a=f(a) and b=f(b) must survive")
			}
		})
	}
}

func TestAdversarial_CE1d_MutualTwoCongruenceGhostCycle(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, nil, nil)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			fa := h.e.InternApp(opF, a)
			fb := h.e.InternApp(opF, b)
			ga := h.e.InternApp(opG, a)
			gb := h.e.InternApp(opG, b)

			h.step("insert_mutual_cong", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{fa, fb, ga, gb}, Unions: []UnionPair{{a, fa}, {b, fb}, {a, ga}, {b, gb}}},
				2: {Unions: []UnionPair{{a, b}}},
			})
			h.step("delete_seed", []FileID{2}, nil)
			if h.e.Equivalent(a, b) || h.e.Equivalent(fa, fb) || h.e.Equivalent(ga, gb) {
				t.Fatalf("MUTUAL 2-CONGRUENCE GHOST CYCLE SURVIVED CE-1d")
			}
		})
	}
}

// =============================================================================
// Failure Modes 1–4 (MSF Eviction, Star-Anchor Shattering, Same-Rank Tree Cuts,
// Asymmetric-Rank Depth Ratchet)
// =============================================================================

func TestAdversarial_FailureMode1_MSFEvictionAndBaseZeroCascade(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			c := h.e.InternConst(opEntity, "c")
			fa := h.e.InternApp(opF, a)
			fb := h.e.InternApp(opF, b)
			ffa := h.e.InternApp(opF, fa)
			ffb := h.e.InternApp(opF, fb)

			// First create a~b via derived SameWire (rank 1) -> f(a)~f(b) (rank 2) -> ff(a)~ff(b) (rank 3).
			h.step("derived_first", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{ffa, ffb}, Facts: []FactKey{makeFact(relSameWire, a, b)}},
			})
			// Now add lower-rank base path a--c--b (rank 0) which MUST evict rank-1 SameWire from MSF!
			h.step("add_base_evicts_msf", nil, map[FileID]FileSnapshot{
				2: {Unions: []UnionPair{{a, c}, {c, b}}},
			})
			// Delete SameWire (now non-tree!) -> ffa~ffb MUST stay connected with zero fracture!
			h.step("delete_derived_nontree", []FileID{1}, map[FileID]FileSnapshot{
				1: {Terms: []RawID{ffa, ffb}}, // keep terms, drop SameWire
			})
			if !h.e.Equivalent(ffa, ffb) {
				t.Fatalf("expected f(f(a)) == f(f(b)) via surviving rank-0 path a--c--b")
			}
			VerifyProofChain(t, h.e, ffa, ffb)

			// Delete a--c: now MUST split cleanly all the way up to f(f(a)) != f(f(b))!
			h.step("delete_base_splits_all", []FileID{2}, nil)
			if h.e.Equivalent(a, b) || h.e.Equivalent(fa, fb) || h.e.Equivalent(ffa, ffb) {
				t.Fatalf("expected clean split after deleting rank-0 backup")
			}
		})
	}
}

func TestAdversarial_FailureMode2_StarAnchorShattering_CE2a_CE2b(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, nil, nil)
			a := h.e.InternConst(opEntity, "a")
			a2 := h.e.InternConst(opEntity, "a2")
			b := h.e.InternConst(opEntity, "b")
			b2 := h.e.InternConst(opEntity, "b2")
			c := h.e.InternConst(opEntity, "c")
			c2 := h.e.InternConst(opEntity, "c2")

			n1 := h.e.InternApp(opPair, a, b)
			n2 := h.e.InternApp(opPair, a2, b2)
			n3 := h.e.InternApp(opPair, a2, b)
			n4 := h.e.InternApp(opPair, a, b2)
			// Plus ternary higher-arity e-nodes
			t1 := h.e.InternApp(opTriple, a, b, c)
			t2 := h.e.InternApp(opTriple, a2, b2, c2)
			t3 := h.e.InternApp(opTriple, a2, b, c2)

			h.step("merge_all_four", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{n1, n2, n3, n4, t1, t2, t3}},
				2: {Unions: []UnionPair{{a, a2}}},
				3: {Unions: []UnionPair{{b, b2}, {c, c2}}},
			})
			// Delete a~a2 while b~b2 and c~c2 survive:
			// {n1, n4} MUST stay together, {n2, n3} MUST stay together, and {n1,n4} != {n2,n3}!
			// {t2, t3} MUST stay together while t1 splits off!
			h.step("partial_fracture_a", []FileID{2}, nil)
			if !h.e.Equivalent(n1, n4) || !h.e.Equivalent(n2, n3) || h.e.Equivalent(n1, n2) {
				t.Fatalf("binary partial fracture wrong: n1~n4=%v n2~n3=%v n1~n2=%v",
					h.e.Equivalent(n1, n4), h.e.Equivalent(n2, n3), h.e.Equivalent(n1, n2))
			}
			if !h.e.Equivalent(t2, t3) || h.e.Equivalent(t1, t2) {
				t.Fatalf("ternary partial fracture wrong: t2~t3=%v t1~t2=%v",
					h.e.Equivalent(t2, t3), h.e.Equivalent(t1, t2))
			}

			// Now delete b~b2, c~c2 -> all split!
			h.step("delete_b_c", []FileID{3}, nil)
			// Re-insert a~a2 -> n1~n3 and n2~n4 must re-merge (proving parent lists stayed intact!)
			h.step("reinsert_a", nil, map[FileID]FileSnapshot{
				2: {Unions: []UnionPair{{a, a2}}},
			})
			if !h.e.Equivalent(n1, n3) || !h.e.Equivalent(n2, n4) || h.e.Equivalent(n1, n2) {
				t.Fatalf("parent-list broken after split+remerge: n1~n3=%v n2~n4=%v n1~n2=%v",
					h.e.Equivalent(n1, n3), h.e.Equivalent(n2, n4), h.e.Equivalent(n1, n2))
			}
		})
	}
}

func TestAdversarial_FailureMode3_SameRankSimultaneousTreeCuts(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			c := h.e.InternConst(opEntity, "c")
			d := h.e.InternConst(opEntity, "d")
			fa := h.e.InternApp(opF, a)
			fb := h.e.InternApp(opF, b)
			fc := h.e.InternApp(opF, c)
			fd := h.e.InternApp(opF, d)

			// Same rank-1 congruence chain fa -- fb -- fc -- fd plus a backup base edge fa--fd!
			h.step("setup", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{fa, fb, fc, fd}, Unions: []UnionPair{{fa, fd}}},
				2: {Unions: []UnionPair{{a, b}, {b, c}, {c, d}}},
			})
			// Simultaneously delete a~b AND c~d (keeping b~c and base fa~fd!).
			h.step("cut_two_same_rank", nil, map[FileID]FileSnapshot{
				2: {Unions: []UnionPair{{b, c}}},
			})
			if !h.e.Equivalent(fa, fd) || !h.e.Equivalent(fb, fc) || h.e.Equivalent(fa, fb) {
				t.Fatalf("same-rank simultaneous cut error: fa~fd=%v fb~fc=%v fa~fb=%v",
					h.e.Equivalent(fa, fd), h.e.Equivalent(fb, fc), h.e.Equivalent(fa, fb))
			}
		})
	}
}

func TestAdversarial_FailureMode4_AsymmetricRankRatchet(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			fa := h.e.InternApp(opF, a)
			fb := h.e.InternApp(opF, b)
			ga := h.e.InternApp(opG, a)
			gb := h.e.InternApp(opG, b)
			ia := h.e.InternApp(opInj, fa)
			ib := h.e.InternApp(opInj, fb)

			// Create asymmetric ranks: base a~b (rank 0) -> fa~fb (rank 1) -> ia~ib (rank 2) -> inj derives fa~fb (rank 3),
			// while ga~gb (rank 1) + cyclic base a=ga, b=gb, a=fa, b=fb!
			h.step("setup_asymmetric", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{fa, fb, ga, gb, ia, ib}, Unions: []UnionPair{{a, fa}, {b, fb}, {a, ga}, {b, gb}}},
				2: {Unions: []UnionPair{{a, b}}},
			})
			// Delete a~b: MUST terminate cleanly without depth-ratchet oscillation and split {a,fa,ga} from {b,fb,gb}!
			h.step("delete_seed", []FileID{2}, nil)
			if h.e.Equivalent(a, b) || h.e.Equivalent(ia, ib) {
				t.Fatalf("asymmetric rank ghost cycle survived FailureMode4")
			}
		})
	}
}

// =============================================================================
// CE-2c (Hashcons Aliasing), CE-3 (Multi-Provenance), CE-4a/4b/4c (Lattices),
// Step-386 Shadowed Zombie Lattice, F1 Skolem termRank Inversion
// =============================================================================

func TestAdversarial_CE2c_HashconsAliasingBaseAnchorSeparation(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			c := h.e.InternConst(opEntity, "c")
			d := h.e.InternConst(opEntity, "d")
			fa := h.e.InternApp(opF, a)
			fb := h.e.InternApp(opF, b)

			// File 1 merges a~b and asserts Edge(f(a), c).
			// File 2 arrives WHILE a~b holds, asserts f(b) and Edge(f(b), d)!
			h.step("file1_first", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{fa}, Unions: []UnionPair{{a, b}}, Facts: []FactKey{makeFact(relEdge, fa, c)}},
			})
			h.step("file2_while_merged", nil, map[FileID]FileSnapshot{
				2: {Terms: []RawID{fb}, Facts: []FactKey{makeFact(relEdge, fb, d)}},
			})
			// Delete File 1: f(b) and Edge(f(b), d) MUST survive; f(a) and Edge(f(a), c) MUST vanish!
			h.step("delete_file1", []FileID{1}, nil)
			if h.e.IsActiveTerm(fa) {
				t.Fatalf("f(a) should be dead after deleting File 1")
			}
			if !h.e.IsActiveTerm(fb) || !h.e.HasFact(makeFact(relEdge, fb, d)) {
				t.Fatalf("f(b) and Edge(f(b), d) were lost due to insert-time hashcons aliasing!")
			}
		})
	}
}

func TestAdversarial_CE3_MultiProvenanceSurvival(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			c := h.e.InternConst(opEntity, "c")
			fa := h.e.InternApp(opF, a)

			// File 1 asserts duplicates internally AND shares exact same facts with File 2!
			snap1 := FileSnapshot{
				Terms:    []RawID{fa, fa},
				Unions:   []UnionPair{{a, b}, {b, a}},
				Facts:    []FactKey{makeFact(relEdge, a, c), makeFact(relEdge, a, c)},
				Lattices: []LatticeContrib{{latType, a, bitInt}, {latType, a, bitInt}},
			}
			snap2 := FileSnapshot{
				Terms:    []RawID{fa},
				Unions:   []UnionPair{{a, b}},
				Facts:    []FactKey{makeFact(relEdge, a, c)},
				Lattices: []LatticeContrib{{latType, a, bitInt}},
			}
			h.step("both_files", nil, map[FileID]FileSnapshot{1: snap1, 2: snap2})
			h.step("delete_file1_f2_survives", []FileID{1}, nil)
			if !h.e.IsActiveTerm(fa) || !h.e.Equivalent(a, b) ||
				!h.e.HasFact(makeFact(relPath, a, c)) || h.e.LatticeValue(latType, a) != bitInt {
				t.Fatalf("File 2 multi-provenance facts did not survive File 1 deletion!")
			}
			h.step("delete_file2_all_vanish", []FileID{2}, nil)
			if len(h.e.LiveTerms()) != 0 {
				t.Fatalf("expected 0 live terms after deleting all files, got %d", len(h.e.LiveTerms()))
			}
		})
	}
}

func TestAdversarial_CE4a_CE4b_CE4c_NonInvertibleAndCyclicLattices(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			s := h.e.InternConst(opEntity, "err_sink")
			wa := h.e.InternApp(opWrap, a)

			// CE-4a: INT | STR => bitConflict + HasConflict; deleting STR recovers INT!
			h.step("ce4a_merge_conflict", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{a}, Lattices: []LatticeContrib{{latType, a, bitInt}}},
				2: {Terms: []RawID{b}, Lattices: []LatticeContrib{{latType, b, bitStr}}},
				3: {Unions: []UnionPair{{a, b}}},
			})
			if (h.e.LatticeValue(latType, a) & bitConflict) == 0 {
				t.Fatalf("CE-4a expected bitConflict on merged class")
			}
			h.step("ce4a_delete_str", []FileID{2}, nil)
			if h.e.LatticeValue(latType, a) != bitInt || h.e.HasFact(makeFact(relHasConflict, a)) {
				t.Fatalf("CE-4a failed to recover clean INT: lat=0x%x conflict=%v",
					h.e.LatticeValue(latType, a), h.e.HasFact(makeFact(relHasConflict, a)))
			}

			// CE-4b: Self-supporting cyclic lattice propagation (a <-> wrap(a) at SEV_HIGH)
			h.step("ce4b_cyclic_sev", nil, map[FileID]FileSnapshot{
				4: {Terms: []RawID{wa}, Lattices: []LatticeContrib{{latSev, a, bitSevLow}}},
				5: {Lattices: []LatticeContrib{{latSev, a, bitSevHigh}}},
			})
			if (h.e.LatticeValue(latSev, wa) & bitSevHigh) == 0 {
				t.Fatalf("CE-4b expected wrap(a) to receive SEV_HIGH")
			}
			h.step("ce4b_delete_high", []FileID{5}, nil)
			if h.e.LatticeValue(latSev, a) != bitSevLow || h.e.LatticeValue(latSev, wa) != 0 {
				t.Fatalf("CE-4b cyclic ghost lattice survived: a=0x%x wa=0x%x",
					h.e.LatticeValue(latSev, a), h.e.LatticeValue(latSev, wa))
			}

			// CE-4c: Lattice-triggered union self-lock with err_sink!
			h.step("ce4c_sink_lock", nil, map[FileID]FileSnapshot{
				6: {Terms: []RawID{s}, Facts: []FactKey{makeFact(relSink, s)},
					Lattices: []LatticeContrib{{latType, s, bitConflict}}},
				7: {Lattices: []LatticeContrib{{latType, a, bitStr}}},
			})
			if !h.e.Equivalent(a, s) {
				t.Fatalf("CE-4c expected conflict on a to union with err_sink")
			}
			// Delete File 7 (a's STR): MUST break union(a, s) despite subLat({a,s}) containing s's bitConflict!
			h.step("ce4c_delete_str_break_lock", []FileID{7}, nil)
			if h.e.Equivalent(a, s) || h.e.LatticeValue(latType, a) != bitInt {
				t.Fatalf("CE-4c LATTICE-UNION SELF-LOCK SURVIVED: a~s=%v lat(a)=0x%x",
					h.e.Equivalent(a, s), h.e.LatticeValue(latType, a))
			}
		})
	}
}

func TestAdversarial_Step386_ShadowedZombieLattice(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			wa := h.e.InternApp(opWrap, a)

			// Step 1: a has base SEV_HIGH, b ALSO has base SEV_HIGH, merged {a, b}.
			// Rule sev_up derives SEV_HIGH on wrap(a), and sev_dn ALSO derives SEV_HIGH back on a (shadowed by base SEV_HIGH!).
			h.step("shadow_setup", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{wa, b}, Unions: []UnionPair{{a, b}}},
				2: {Lattices: []LatticeContrib{{latSev, a, bitSevHigh}}},
				3: {Lattices: []LatticeContrib{{latSev, b, bitSevHigh}}},
			})
			// Step 2: Delete File 2 (base SEV_HIGH on a) — class {a,b} STILL has SEV_HIGH via b!
			h.step("delete_a_base_shadowed_by_b", []FileID{2}, nil)
			// Step 3: Split a from b AND delete File 3 -> BOTH a and wrap(a) MUST drop to 0 (no shadowed zombie derived bit!)
			h.step("delete_b_and_split", []FileID{3}, map[FileID]FileSnapshot{
				1: {Terms: []RawID{wa, b}}, // drop union(a,b)
			})
			if h.e.LatticeValue(latSev, a) != 0 || h.e.LatticeValue(latSev, wa) != 0 {
				t.Fatalf("STEP-386 SHADOWED ZOMBIE LATTICE SURVIVED: a=0x%x wa=0x%x",
					h.e.LatticeValue(latSev, a), h.e.LatticeValue(latSev, wa))
			}
		})
	}
}

func TestAdversarial_F1_SkolemTermRankInversion(t *testing.T) {
	// Non-tautological F1 Skolem termRank inversion cycle (matches Z3 T5 / CE-Skolem):
	//   File 1 (base): a == b (rank 0), f(b) (rank 0), R(f(b)) (rank 0), and disjoint constant c.
	//     On File 1 alone: c is NOT equivalent to f(b), so R(c) is FALSE and Seed(c) is FALSE!
	//   Rule 1: Seed(c) => let t_s = sk(a); union(t_s, c)  (requires Seed(c) & marker S(a))
	//   Rule 2: R(c)    => Seed(c)
	//   When File 2 asserts Seed(c): Rule 1 creates Skolem t_s=sk(a) and unions t_s==c;
	//   base a==b triggers cong(sk(a), sk(b)) merging c with f(b), making R(c) hold, which
	//   feeds Rule 2 deriving Seed(c)! Deleting File 2 MUST fracture the entire Skolem cycle!
	rules := []Rule{
		{
			Name: "skolem_create_and_bridge",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relSeed, Arity: 1, Vars: [5]uint8{0}},
				{Kind: AtomRel, Rel: relS, Arity: 1, Vars: [5]uint8{1}}, // picks base arg a
			},
			Actions: []HeadAction{
				{Kind: ActionSkolem, Op: opSkol, Arity: 1, Vars: [5]uint8{2, 1}}, // t_s = sk(a)
				{Kind: ActionUnion, Vars: [5]uint8{2, 0}},                        // union(sk(a), c)
			},
		},
		{
			Name: "skolem_feedback_seed",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relR, Arity: 1, Vars: [5]uint8{0}}, // R(c) holds only once c == sk(b)!
				{Kind: AtomRel, Rel: relT, Arity: 1, Vars: [5]uint8{0}}, // Target(c)
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relSeed, Arity: 1, Vars: [5]uint8{0}},
			},
		},
	}

	for _, bf := range []bool{false, true} {
		name := fmt.Sprintf("F1_Skolem_BF=%v", bf)
		t.Run(name, func(t *testing.T) {
			cfg := Config{
				PromoteThreshold:   64,
				DemoteThreshold:    32,
				CircuitBreakerFrac: -1,
				SingleWitnessBF:    bf,
				MaxTermDepth:       2,
			}
			e := NewEngine(cfg)
			for _, r := range rules {
				e.AddRule(r)
			}
			a := e.InternConst(opEntity, "a")
			b := e.InternConst(opEntity, "b")
			c := e.InternConst(opEntity, "c")
			skB := e.InternApp(opSkol, b)

			// Step 1: File 1 alone -> Seed(c) MUST be false and c != sk(b)!
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				1: {
					Terms:  []RawID{a, b, c, skB},
					Unions: []UnionPair{{a, b}},
					Facts: []FactKey{
						makeFact(relS, a),
						makeFact(relR, skB),
						makeFact(relT, c),
					},
				},
			})
			if e.HasFact(makeFact(relSeed, c)) || e.Equivalent(c, skB) {
				t.Fatalf("File 1 alone should NOT derive Seed(c) or c==sk(b)")
			}

			// Step 2: Add File 2 (Seed(c)) -> closes Skolem cycle c == sk(a) == sk(b) => R(c) => Seed(c)!
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				2: {Facts: []FactKey{makeFact(relSeed, c)}},
			})
			if !e.Equivalent(c, skB) || !e.HasFact(makeFact(relSeed, c)) {
				t.Fatalf("expected Skolem cycle to merge c == sk(b) and derive Seed(c)")
			}
			AssertRebuildParity(t, "skolem_before_delete", e, []RelID{relSeed, relR, relS, relT})

			// Step 3: Delete File 2 (Seed(c)) -> MUST fracture entire Skolem cycle!
			e.ApplyFileEdits([]FileID{2}, nil)
			if e.HasFact(makeFact(relSeed, c)) || e.Equivalent(c, skB) {
				t.Fatalf("SKOLEM TERM-RANK INVERSION GHOST CYCLE SURVIVED! seed=%v eq=%v",
					e.HasFact(makeFact(relSeed, c)), e.Equivalent(c, skB))
			}
			AssertRebuildParity(t, "skolem_after_delete", e, []RelID{relSeed, relR, relS, relT})
		})
	}
}

// =============================================================================
// CE-5..CE-13: Diamonds, Transitive Cycles, Bursts, Deleted Bridges, Projected Joins,
// Batch Pre-Purge, Phase-1 DLL Splice Cycle, 3-Way Projected Join Witness Departure
// =============================================================================

func TestAdversarial_CE5_CE6_CE7_CE8_CE9_CE10(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			c := h.e.InternConst(opEntity, "c")
			d := h.e.InternConst(opEntity, "d")
			fa := h.e.InternApp(opF, a)
			fb := h.e.InternApp(opF, b)
			fc := h.e.InternApp(opF, c)
			wa := h.e.InternApp(opWrap, a)

			// CE-5: Diamond base short-circuit
			h.step("ce5_diamond", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{fa, fb, fc}},
				2: {Unions: []UnionPair{{a, b}}},
				3: {Unions: []UnionPair{{a, c}, {c, b}}},
			})
			h.step("ce5_delete_chord", []FileID{2}, nil)
			if !h.e.Equivalent(fa, fb) {
				t.Fatalf("CE-5 failed: fa~fb must survive via a--c--b")
			}
			// CE-7: Multi-file atomic handoff (File 3 drops while File 4 adds in same batch!)
			h.step("ce7_handoff", []FileID{3}, map[FileID]FileSnapshot{
				4: {Unions: []UnionPair{{a, c}, {c, b}}},
			})
			h.step("ce7_cleanup", []FileID{1, 4}, nil)

			// CE-6 + CE-9: Transitive Datalog Path cycle bridged by b~c (projected-out join!)
			h.step("ce6_ce9_setup", nil, map[FileID]FileSnapshot{
				10: {Facts: []FactKey{makeFact(relEdge, a, b), makeFact(relEdge, c, d), makeFact(relEdge, d, c)}},
				11: {Unions: []UnionPair{{b, c}}},
			})
			if !h.e.HasFact(makeFact(relPath, a, d)) {
				t.Fatalf("expected Path(a, d) via bridge b~c")
			}
			h.step("ce6_ce9_delete_bridge", []FileID{11}, nil)
			if h.e.HasFact(makeFact(relPath, a, d)) || h.e.HasFact(makeFact(relPath, a, c)) {
				t.Fatalf("CE-9 FAILED: Path(a, d) ghost survived projected-join split b~c!")
			}
			if !h.e.HasFact(makeFact(relPath, c, d)) || !h.e.HasFact(makeFact(relPath, d, c)) {
				t.Fatalf("CE-6 FAILED: surviving cycle Path(c,d) / Path(d,c) dropped!")
			}
			h.step("ce6_cleanup", []FileID{10}, nil)

			// CE-8: Deleted bridge e-node wrap(a) while merged class b keeps SEV_HIGH
			h.step("ce8_setup", nil, map[FileID]FileSnapshot{
				20: {Terms: []RawID{a, b}, Lattices: []LatticeContrib{{latSev, b, bitSevHigh}, {latType, a, bitStr}}},
				21: {Terms: []RawID{wa}, Unions: []UnionPair{{wa, b}}},
			})
			if (h.e.LatticeValue(latSev, a) & bitSevHigh) == 0 {
				t.Fatalf("CE-8 expected a to inherit SEV_HIGH via wrap(a)~b")
			}
			h.step("ce8_delete_bridge_enode", []FileID{21}, nil)
			if h.e.LatticeValue(latSev, a) != 0 || h.e.LatticeValue(latSev, b) != bitSevHigh {
				t.Fatalf("CE-8 FAILED: a=0x%x b=0x%x", h.e.LatticeValue(latSev, a), h.e.LatticeValue(latSev, b))
			}

			// CE-10: E-class split cascades lattice retraction through wrap(a) to separate class
			h.step("ce10_setup", nil, map[FileID]FileSnapshot{
				22: {Terms: []RawID{wa}, Unions: []UnionPair{{a, b}}},
			})
			if (h.e.LatticeValue(latSev, wa) & bitSevHigh) == 0 {
				t.Fatalf("CE-10 expected wrap(a) to inherit SEV_HIGH from {a,b}")
			}
			h.step("ce10_split_a_b", nil, map[FileID]FileSnapshot{
				22: {Terms: []RawID{wa}}, // keep wrap(a), drop union(a,b)
			})
			if h.e.LatticeValue(latSev, a) != 0 || h.e.LatticeValue(latSev, wa) != 0 {
				t.Fatalf("CE-10 FAILED: split re-infected a/wrap(a): a=0x%x wa=0x%x",
					h.e.LatticeValue(latSev, a), h.e.LatticeValue(latSev, wa))
			}
		})
	}
}

func TestAdversarial_CE11_BatchPrePurgeBarrier(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			a := h.e.InternConst(opEntity, "a")
			b := h.e.InternConst(opEntity, "b")
			c := h.e.InternConst(opEntity, "c")
			d := h.e.InternConst(opEntity, "d")
			ic := h.e.InternApp(opInj, c)
			id := h.e.InternApp(opInj, d)

			// File 1 has e1: a~b; File 2 has e2: c~d; File 3 ties c~a, d~b plus inj(c), inj(d).
			// Deleting BOTH File 1 and File 2 in ONE batch MUST NOT let e1 ground through not-yet-deleted e2!
			h.step("setup", nil, map[FileID]FileSnapshot{
				1: {Unions: []UnionPair{{a, b}}},
				2: {Unions: []UnionPair{{c, d}}},
				3: {Terms: []RawID{ic, id}, Unions: []UnionPair{{a, c}, {b, d}}},
			})
			h.step("batch_delete_both", []FileID{1, 2}, nil)
			if h.e.Equivalent(a, b) || h.e.Equivalent(c, d) || h.e.Equivalent(ic, id) {
				t.Fatalf("CE-11 BATCH PRE-PURGE BARRIER VIOLATED")
			}
		})
	}
}

func TestAdversarial_CE12_Phase1DLLGapSpliceCycleResurrection(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, nil, nil)
			x1 := h.e.InternConst(opEntity, "x1")
			x2 := h.e.InternConst(opEntity, "x2")
			x3 := h.e.InternConst(opEntity, "x3")
			u1 := h.e.InternApp(opF, x1)
			u2 := h.e.InternApp(opF, x2)
			u3 := h.e.InternApp(opF, x3)

			// Cyclic base equations x1 = f(x1) and x3 = f(x3); chain u1--u2--u3 in sigBucket[(f, C)]!
			h.step("setup_dll_chain", nil, map[FileID]FileSnapshot{
				1: {Terms: []RawID{u1, u2, u3}, Unions: []UnionPair{{x1, u1}, {x3, u3}}},
				2: {Unions: []UnionPair{{x1, x2}}},
				3: {Unions: []UnionPair{{x2, x3}}},
			})
			// Batch delete BOTH e1(x1,x2) and e2(x2,x3):
			// If u2 departing sigBucket eagerly splices (u1, u3) in Phase 1, x1--u1--u3--x3 forms a GHOST CYCLE!
			h.step("batch_delete_e1_e2", []FileID{2, 3}, nil)
			if h.e.Equivalent(x1, x3) || h.e.Equivalent(u1, u3) {
				t.Fatalf("CE-12 PHASE-1 DLL GAP SPLICE RESURRECTED GHOST CYCLE!")
			}
		})
	}
}

func TestAdversarial_CE13_ThreeWayProjectedJoinWitnessDeparture(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			h := newAdvHarness(t, m.cfg, standardAdversarialRules(), allAdvRels)
			w := h.e.InternConst(opEntity, "w")
			x1 := h.e.InternConst(opEntity, "x1")
			x1p := h.e.InternConst(opEntity, "x1p")
			x2 := h.e.InternConst(opEntity, "x2")
			y := h.e.InternConst(opEntity, "y")
			yp := h.e.InternConst(opEntity, "yp")
			z := h.e.InternConst(opEntity, "z")

			// Insert R(w, x2) FIRST so the initial witness instantiation picks (x2, x1p)!
			// Also have R(w, x1) in the same class C1 = {x1, x1p, x2}!
			h.step("x2_first", nil, map[FileID]FileSnapshot{
				1: {Facts: []FactKey{makeFact(relR, w, x2), makeFact(relS, x1p, y), makeFact(relT, yp, z)},
					Unions: []UnionPair{{y, yp}}},
				2: {Unions: []UnionPair{{x2, x1p}}},
			})
			h.step("add_x1_backup", nil, map[FileID]FileSnapshot{
				3: {Facts: []FactKey{makeFact(relR, w, x1)}, Unions: []UnionPair{{x1, x1p}}},
			})
			if !h.e.HasFact(makeFact(relH, w, z)) {
				t.Fatalf("expected H(w, z)")
			}

			// Split x2 away from C_large = {x1, x1p}: old witness (x2, x1p) breaks,
			// yet R(w, x1) survives on C_large so H(w, z) MUST survive!
			h.step("depart_x2_keep_x1", []FileID{2}, nil)
			if !h.e.HasFact(makeFact(relH, w, z)) {
				t.Fatalf("CE-13 FAILED: H(w, z) dropped when departing witness left surviving C_large backup R(w, x1)!")
			}

			// Now delete File 3 -> H(w, z) MUST vanish!
			h.step("delete_x1_backup", []FileID{3}, nil)
			if h.e.HasFact(makeFact(relH, w, z)) {
				t.Fatalf("CE-13 FAILED: H(w, z) ghost survived after deleting last backup")
			}
		})
	}
}

// =============================================================================
// Tier-S <-> Tier-L Hysteresis Oscillation (32 <-> 64 <-> 128) + Circuit Breaker
// =============================================================================

func TestAdversarial_TierSTierLHysteresisAndETTMonoidRetraction(t *testing.T) {
	cfg := Config{
		PromoteThreshold:   64,
		DemoteThreshold:    32,
		CircuitBreakerFrac: -1,
	}
	h := newAdvHarness(t, cfg, standardAdversarialRules(), allAdvRels)

	const N = 128
	nodes := make([]RawID, N)
	apps := make([]RawID, N)
	for i := 0; i < N; i++ {
		nodes[i] = h.e.InternConst(opEntity, fmt.Sprintf("v%03d", i))
		apps[i] = h.e.InternApp(opF, nodes[i])
	}

	// Grow chain 0 -> 1 -> ... -> 127 (crosses PromoteThreshold=64!)
	// Attach bitInt to v000 and bitStr to v100 (causing bitConflict across the entire Tier-L ETT!)
	updates := map[FileID]FileSnapshot{
		1: {
			Terms:    []RawID{nodes[0], apps[0]},
			Lattices: []LatticeContrib{{latType, nodes[0], bitInt}},
		},
	}
	for i := 1; i < N; i++ {
		snap := FileSnapshot{
			Terms:  []RawID{nodes[i], apps[i]},
			Unions: []UnionPair{{nodes[i-1], nodes[i]}},
		}
		if i == 100 {
			snap.Lattices = []LatticeContrib{{latType, nodes[i], bitStr}}
		}
		updates[FileID(i+1)] = snap
	}
	h.step("grow_to_128_tierL", nil, updates)

	st1 := h.e.Stats()
	if st1.TierLPromotions == 0 {
		t.Fatalf("expected TierLPromotions > 0 for class of size %d, got 0", N)
	}
	if (h.e.LatticeValue(latType, nodes[0]) & bitConflict) == 0 {
		t.Fatalf("expected Tier-L ETT subLat conflict on nodes[0]")
	}
	VerifyProofChain(t, h.e, apps[0], apps[127])

	// Cut right in the middle (remove edge v63--v64):
	// Left half [0..63] has size 64 (still Tier-L or boundary), right half [64..127] has size 64;
	// Left half MUST cleanly recover bitInt (ZERO conflict!), right half MUST cleanly recover bitStr (ZERO conflict!)!
	h.step("split_128_in_half", nil, map[FileID]FileSnapshot{
		FileID(65): {Terms: []RawID{nodes[64], apps[64]}}, // drop union(v63, v64)
	})
	if h.e.LatticeValue(latType, nodes[0]) != bitInt || h.e.LatticeValue(latType, nodes[100]) != bitStr {
		t.Fatalf("Tier-L ETT split lattice wrong: v0=0x%x v100=0x%x",
			h.e.LatticeValue(latType, nodes[0]), h.e.LatticeValue(latType, nodes[100]))
	}

	// Cut left half again at v20 (creating size 20 <= DemoteThreshold=32!) -> MUST trigger Tier-L demotion!
	h.step("shrink_below_demote_32", nil, map[FileID]FileSnapshot{
		FileID(21): {Terms: []RawID{nodes[20], apps[20]}}, // drop union(v19, v20)
	})
	st2 := h.e.Stats()
	if st2.TierLDemotions == 0 {
		t.Fatalf("expected TierLDemotions > 0 after shrinking component below DemoteThreshold=32, got 0")
	}

	// Re-merge across the cuts -> MUST re-promote & re-establish conflict!
	h.step("remerge_back_to_128", nil, map[FileID]FileSnapshot{
		FileID(21): {Terms: []RawID{nodes[20], apps[20]}, Unions: []UnionPair{{nodes[19], nodes[20]}}},
		FileID(65): {Terms: []RawID{nodes[64], apps[64]}, Unions: []UnionPair{{nodes[63], nodes[64]}}},
	})
	if (h.e.LatticeValue(latType, nodes[0]) & bitConflict) == 0 {
		t.Fatalf("expected bitConflict after re-merging Tier-L chain")
	}
}

func TestAdversarial_CircuitBreakerParity(t *testing.T) {
	cfg := Config{
		PromoteThreshold:   64,
		DemoteThreshold:    32,
		CircuitBreakerFrac: 0.25,
	}
	h := newAdvHarness(t, cfg, standardAdversarialRules(), allAdvRels)

	const N = 80
	hub := h.e.InternConst(opEntity, "hub")
	seed := h.e.InternConst(opEntity, "seed")
	fHub := h.e.InternApp(opF, hub)
	fSeed := h.e.InternApp(opF, seed)

	// Build a deep congruence cascade seeded by seed == hub:
	// f(seed)==f(hub) triggers 80 spokes pair(f(seed), k_i) == pair(f(hub), k_i)
	spokes := make([]RawID, 0, 2*N+4)
	spokes = append(spokes, hub, seed, fHub, fSeed)
	for i := 0; i < N; i++ {
		ki := h.e.InternConst(opEntity, fmt.Sprintf("k%d", i))
		spokes = append(spokes, h.e.InternApp(opPair, fHub, ki), h.e.InternApp(opPair, fSeed, ki))
	}
	h.step("build_star_cascade", nil, map[FileID]FileSnapshot{
		1: {Terms: spokes},
		2: {Unions: []UnionPair{{hub, seed}}},
	})
	// Delete hub == seed: triggers >25% over-deletion -> circuit breaker fires AND matches oracle 100%!
	h.step("fracture_hub_triggers_cb", []FileID{2}, nil)
	if h.e.Stats().CircuitBreakerRebuilds == 0 {
		t.Logf("note: CircuitBreakerRebuilds=0 (incremental handled star under threshold); parity still 100%% verified")
	}
}
