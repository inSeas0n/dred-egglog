package egglog

import (
	"fmt"
	"testing"
)

func TestBacktrackingCapacityGrowthAndDerivKeyRegression(t *testing.T) {
	// 1. Multi-branch DFS backtracking across AtomRel + AtomTerm + AtomEq + AtomLatGuard +
	//    AtomAttrEq + AtomAttrNotEq where early branches fail mid-join and MUST cleanly unwind
	//    bindings/witnesses without leaking into sibling branches.
	const (
		opNode     OpID   = 1
		opWrap     OpID   = 2
		relEdge    RelID  = 10
		relReach   RelID  = 11
		relFlagged RelID  = 12
		latTrust   LatID  = 0
		attrKind   uint8  = 1
		bitHigh    uint64 = 1 << 1
	)

	rules := []Rule{
		{
			Name: "edge_with_guards_and_attrs",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relEdge, Arity: 2, Vars: [MaxTermArity + 1]uint8{0, 1}},
				{Kind: AtomTerm, Op: opWrap, Arity: 1, Vars: [MaxTermArity + 1]uint8{2, 0}},
				{Kind: AtomAttrEq, AttrKey: attrKind, AttrVal: 42, Vars: [MaxTermArity + 1]uint8{0}},
				{Kind: AtomAttrNotEq, AttrKey: attrKind, Vars: [MaxTermArity + 1]uint8{0, 1}},
				{Kind: AtomLatGuard, Lat: latTrust, Mask: bitHigh, Vars: [MaxTermArity + 1]uint8{0}},
				{Kind: AtomEq, Vars: [MaxTermArity + 1]uint8{2, 2}},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relFlagged, Arity: 2, Vars: [MaxTermArity + 1]uint8{0, 1}},
			},
		},
		{
			Name: "transitive_reach",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relEdge, Arity: 2, Vars: [MaxTermArity + 1]uint8{0, 1}},
				{Kind: AtomRel, Rel: relEdge, Arity: 2, Vars: [MaxTermArity + 1]uint8{1, 2}},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relReach, Arity: 2, Vars: [MaxTermArity + 1]uint8{0, 2}},
			},
		},
	}

	eng := NewEngine(Config{MaxTermDepth: 4})
	for _, r := range rules {
		eng.AddRule(r)
	}
	oracle := NewFullRebuildOracle(4, rules...)

	// Force multiple capacity doublings (> 600 RawIDs) across forest verts, term slots, and buckets.
	var snap FileSnapshot
	const n = 300
	nodes := make([]RawID, n)
	wraps := make([]RawID, n)
	for i := 0; i < n; i++ {
		nodes[i] = eng.InternConst(opNode, fmt.Sprintf("n%d", i))
		wraps[i] = eng.InternApp(opWrap, nodes[i])
		snap.Terms = append(snap.Terms, nodes[i], wraps[i])
	}
	for i := 0; i < n-1; i++ {
		snap.Facts = append(snap.Facts, FactKey{
			Rel:   relEdge,
			Arity: 2,
			Args:  [MaxTermArity]RawID{nodes[i], nodes[i+1]},
		})
		kindVal := uint32(42)
		if i%3 == 0 {
			kindVal = 99 // Forces AtomAttrNotEq to flip across adjacent edges
		}
		snap.Attrs = append(snap.Attrs, NodeAttr{Term: nodes[i], Key: attrKind, Val: kindVal})
		if i%2 == 0 {
			snap.Lattices = append(snap.Lattices, LatticeContrib{Lat: latTrust, Target: nodes[i], Bits: bitHigh})
		}
	}

	rels := []RelID{relEdge, relReach, relFlagged}
	eng.ApplyFileEdits(nil, map[FileID]FileSnapshot{1: snap})
	oracle.SyncInternTable(eng)
	oracle.ApplyFileEdits(nil, map[FileID]FileSnapshot{1: snap})

	gotFP := EngineFingerprint(t, eng, rels)
	wantFP := oracle.Compute(eng, rels)
	if diff := gotFP.Diff(wantFP); diff != "" {
		t.Fatalf("Engine vs FullRebuildOracle mismatch after insert:\n%s", diff)
	}

	// Incremental update: drop file 1 and verify exact oracle parity (all derived facts retracted).
	eng.ApplyFileEdits([]FileID{1}, nil)
	oracle.ApplyFileEdits([]FileID{1}, nil)
	gotAfter := EngineFingerprint(t, eng, rels)
	wantAfter := oracle.Compute(eng, rels)
	if diff := gotAfter.Diff(wantAfter); diff != "" {
		t.Fatalf("Engine vs FullRebuildOracle mismatch after delete:\n%s", diff)
	}

	// 2. makeDerivDedupKey collision-freedom across FactKey fields, witness slices, and ID boundaries.
	msA := &matchState{
		facts: []FactKey{{Rel: relEdge, Arity: 2, Args: [MaxTermArity]RawID{1, 2}, Tag: 0}},
		terms: []RawID{3},
	}
	msB := &matchState{
		facts: []FactKey{{Rel: relEdge, Arity: 2, Args: [MaxTermArity]RawID{12, 0}, Tag: 0}},
		terms: []RawID{3},
	}
	fk1 := FactKey{Rel: relFlagged, Arity: 2, Args: [MaxTermArity]RawID{1, 2}, Tag: 3}
	fk2 := FactKey{Rel: relFlagged, Arity: 2, Args: [MaxTermArity]RawID{12, 3}, Tag: 0}
	k1 := eng.makeDerivDedupKey(0, 0, ActionFact, 0, 0, fk1, 0, 0, msA)
	k2 := eng.makeDerivDedupKey(0, 0, ActionFact, 0, 0, fk2, 0, 0, msA)
	k3 := eng.makeDerivDedupKey(0, 0, ActionFact, 0, 0, fk1, 0, 0, msB)
	k4 := eng.makeDerivDedupKey(1, 0, ActionFact, 0, 0, fk1, 0, 0, msA)
	if k1 == k2 || k1 == k3 || k1 == k4 || k2 == k3 {
		t.Fatalf("makeDerivDedupKey collision detected: k1=%q k2=%q k3=%q k4=%q", k1, k2, k3, k4)
	}
}

func TestIndexedQueriesAndReusableRebuildParity(t *testing.T) {
	const (
		opSym    OpID   = 1
		opNode   OpID   = 2
		relLink  RelID  = 10
		relReach RelID  = 11
		latFlag  LatID  = 0
		bitA     uint64 = 1 << 0
		bitB     uint64 = 1 << 1
	)

	rules := []Rule{
		{
			Name: "link_to_reach",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relLink, Arity: 2, Vars: [MaxTermArity + 1]uint8{0, 1}},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relReach, Arity: 2, Vars: [MaxTermArity + 1]uint8{0, 1}},
			},
		},
		{
			Name: "reach_trans",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relReach, Arity: 2, Vars: [MaxTermArity + 1]uint8{0, 1}},
				{Kind: AtomRel, Rel: relLink, Arity: 2, Vars: [MaxTermArity + 1]uint8{1, 2}},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relReach, Arity: 2, Vars: [MaxTermArity + 1]uint8{0, 2}},
			},
		},
		{
			Name: "reach_lat_transfer",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relLink, Arity: 2, Vars: [MaxTermArity + 1]uint8{0, 1}},
				{Kind: AtomLatGuard, Lat: latFlag, Mask: bitA, Vars: [MaxTermArity + 1]uint8{0}},
			},
			Actions: []HeadAction{
				{
					Kind:        ActionLat,
					Lat:         latFlag,
					SrcLat:      latFlag,
					SrcVar:      0,
					Vars:        [MaxTermArity + 1]uint8{1},
					LatTransfer: func(in uint64) uint64 { return in },
				},
			},
		},
	}

	eng := NewEngine(Config{
		PromoteThreshold:   64,
		DemoteThreshold:    32,
		CircuitBreakerFrac: 0.35,
		MaxTermDepth:       0,
	})
	for _, r := range rules {
		eng.AddRule(r)
	}
	oracle := NewFullRebuildOracle(0, rules...)
	rels := []RelID{relLink, relReach}

	verifyAll := func(stage string, probeNodes []RawID) {
		t.Helper()
		if err := eng.CheckInvariants(); err != nil {
			t.Fatalf("[%s] CheckInvariants failed: %v", stage, err)
		}
		gotFP := EngineFingerprint(t, eng, rels)
		wantFP := oracle.Compute(eng, rels)
		if diff := gotFP.Diff(wantFP); diff != "" {
			t.Fatalf("[%s] oracle mismatch:\n%s", stage, diff)
		}

		// Verify ForEachClassMember matches ClassMembers exactly.
		seenClasses := map[ClassID]bool{}
		for _, v := range probeNodes {
			if !eng.IsActiveTerm(v) {
				continue
			}
			cid := eng.Find(v)
			if seenClasses[cid] {
				continue
			}
			seenClasses[cid] = true
			wantMembers := eng.ClassMembers(cid)
			var gotMembers []RawID
			eng.ForEachClassMember(cid, func(m RawID) {
				gotMembers = append(gotMembers, m)
			})
			if len(gotMembers) != len(wantMembers) {
				t.Fatalf("[%s] ForEachClassMember len mismatch for class %d: got %d want %d", stage, cid, len(gotMembers), len(wantMembers))
			}
			wantSet := map[RawID]bool{}
			for _, m := range wantMembers {
				wantSet[m] = true
			}
			for _, m := range gotMembers {
				if !wantSet[m] {
					t.Fatalf("[%s] ForEachClassMember unexpected member %d in class %d", stage, m, cid)
				}
			}
		}

		// Verify ForEachFactByCol & QueryFactsByCol exact parity with QueryFacts scan.
		for _, rel := range rels {
			allFacts := eng.QueryFacts(rel)
			for col := uint8(0); col < 2; col++ {
				wantByCid := map[ClassID]map[FactKey]bool{}
				for _, fk := range allFacts {
					c := eng.Find(fk.Args[col])
					if wantByCid[c] == nil {
						wantByCid[c] = map[FactKey]bool{}
					}
					wantByCid[c][fk] = true
				}
				for cid := range seenClasses {
					wantMap := wantByCid[cid]
					gotSlice := eng.QueryFactsByCol(rel, col, cid)
					if len(gotSlice) != len(wantMap) {
						t.Fatalf("[%s] QueryFactsByCol(rel=%d,col=%d,cid=%d) len=%d want=%d", stage, rel, col, cid, len(gotSlice), len(wantMap))
					}
					for _, fk := range gotSlice {
						if !wantMap[fk] {
							t.Fatalf("[%s] QueryFactsByCol returned unexpected fact %+v", stage, fk)
						}
					}
					// Early-stop check on ForEachFactByCol
					if len(wantMap) >= 2 {
						visited := 0
						eng.ForEachFactByCol(rel, col, cid, func(FactKey) bool {
							visited++
							return false
						})
						if visited != 1 {
							t.Fatalf("[%s] ForEachFactByCol early-stop visited %d want 1", stage, visited)
						}
					}
				}
			}
		}
	}

	// Build 80 vertices so a union chain promotes into Tier-L (> 64 vertices).
	const N = 80
	nodes := make([]RawID, N)
	for i := 0; i < N; i++ {
		nodes[i] = eng.InternConst(opNode, fmt.Sprintf("v%d", i))
	}

	// LookupConst hit/miss and strict non-mutation invariant.
	termsBefore := len(eng.terms)
	if id, ok := eng.LookupConst(opNode, "v42"); !ok || id != nodes[42] {
		t.Fatalf("LookupConst existing miss: got (%d, %v), want (%d, true)", id, ok, nodes[42])
	}
	for i := 0; i < 20; i++ {
		if id, ok := eng.LookupConst(opSym, fmt.Sprintf("missing_%d", i)); ok || id != InvalidRaw {
			t.Fatalf("LookupConst missing returned (%d, %v)", id, ok)
		}
	}
	if len(eng.terms) != termsBefore {
		t.Fatalf("LookupConst mutated intern table: before=%d after=%d", termsBefore, len(eng.terms))
	}

	// File 1: vertices 0..79 merged into 1 big Tier-L class (0..71) + chain facts across 72..79.
	snap1 := FileSnapshot{Terms: append([]RawID(nil), nodes...)}
	for i := 0; i < 71; i++ {
		snap1.Unions = append(snap1.Unions, UnionPair{A: nodes[i], B: nodes[i+1]})
	}
	for i := 71; i < N-1; i++ {
		snap1.Facts = append(snap1.Facts, FactKey{Rel: relLink, Arity: 2, Args: [MaxTermArity]RawID{nodes[i], nodes[i+1]}})
	}
	snap1.Lattices = append(snap1.Lattices, LatticeContrib{Lat: latFlag, Target: nodes[0], Bits: bitA | bitB})

	// File 2: bridge link from nodes[73] -> nodes[78] and extra union.
	snap2 := FileSnapshot{
		Terms: []RawID{nodes[73], nodes[78], nodes[79]},
		Facts: []FactKey{{Rel: relLink, Arity: 2, Args: [MaxTermArity]RawID{nodes[73], nodes[78]}}},
	}

	eng.ApplyFileEdits(nil, map[FileID]FileSnapshot{1: snap1, 2: snap2})
	oracle.SyncInternTable(eng)
	oracle.ApplyFileEdits(nil, map[FileID]FileSnapshot{1: snap1, 2: snap2})
	verifyAll("tierL_insert", nodes)

	// Split the Tier-L component below DemoteThreshold (32) by removing edges in file 1.
	snap1Split := FileSnapshot{Terms: append([]RawID(nil), nodes...)}
	for i := 0; i < 20; i++ {
		snap1Split.Unions = append(snap1Split.Unions, UnionPair{A: nodes[i], B: nodes[i+1]})
	}
	for i := 45; i < 65; i++ {
		snap1Split.Unions = append(snap1Split.Unions, UnionPair{A: nodes[i], B: nodes[i+1]})
	}
	for i := 71; i < N-1; i++ {
		snap1Split.Facts = append(snap1Split.Facts, FactKey{Rel: relLink, Arity: 2, Args: [MaxTermArity]RawID{nodes[i], nodes[i+1]}})
	}
	snap1Split.Lattices = append(snap1Split.Lattices, LatticeContrib{Lat: latFlag, Target: nodes[0], Bits: bitA})

	eng.ApplyFileEdits(nil, map[FileID]FileSnapshot{1: snap1Split})
	oracle.ApplyFileEdits(nil, map[FileID]FileSnapshot{1: snap1Split})
	verifyAll("tierL_demote_split", nodes)

	// 5 consecutive RebuildFromBase() cycles to verify resetDerivedState + pooled arenas/maps stay exact.
	for cycle := 0; cycle < 5; cycle++ {
		eng.RebuildFromBase()
		verifyAll(fmt.Sprintf("rebuild_cycle_%d", cycle), nodes)
	}

	// Retract file 2 and re-merge Tier-L to verify pool/slab reuse after demotion & rebuild.
	eng.ApplyFileEdits([]FileID{2}, map[FileID]FileSnapshot{1: snap1})
	oracle.ApplyFileEdits([]FileID{2}, map[FileID]FileSnapshot{1: snap1})
	verifyAll("re_promote_after_reuse", nodes)
}
