package egglog

import (
	"errors"
	"fmt"
	"math/rand"
	"testing"
)

// =============================================================================
// Optimistic Equality Saturation + DRed Rollback Test & Benchmark Suite
// =============================================================================

func assertEngineParityWithCleanRef(
	t *testing.T,
	label string,
	got *Engine,
	gotExt *Extractor,
	ref *Engine,
	refExt *Extractor,
	rels []RelID,
	trackedTerms []RawID,
) {
	t.Helper()

	if err := got.CheckInvariants(); err != nil {
		t.Fatalf("%s: got.CheckInvariants failed: %v", label, err)
	}
	if err := ref.CheckInvariants(); err != nil {
		t.Fatalf("%s: ref.CheckInvariants failed: %v", label, err)
	}
	if gotExt != nil {
		if err := gotExt.CheckInvariants(); err != nil {
			t.Fatalf("%s: gotExt.CheckInvariants failed: %v", label, err)
		}
	}
	if refExt != nil {
		if err := refExt.CheckInvariants(); err != nil {
			t.Fatalf("%s: refExt.CheckInvariants failed: %v", label, err)
		}
	}

	gotFP := EngineFingerprint(t, got, rels)
	refFP := EngineFingerprint(t, ref, rels)
	if diff := refFP.Diff(gotFP); diff != "" {
		t.Fatalf("%s: StateFingerprint mismatch vs clean reference:%s", label, diff)
	}

	// Exact pairwise equivalence + exact MSF extraction cost parity on every tracked term.
	for i, a := range trackedTerms {
		gotAct := got.IsActiveTerm(a)
		refAct := ref.IsActiveTerm(a)
		if gotAct != refAct {
			t.Fatalf("%s: term %d active mismatch: got=%v want=%v", label, a, gotAct, refAct)
		}
		if !gotAct {
			continue
		}
		if gotExt != nil && refExt != nil {
			gc, gok, gerr := gotExt.BestCost(a)
			rc, rok, rerr := refExt.BestCost(a)
			if gerr != nil || rerr != nil {
				t.Fatalf("%s: BestCost(%d) errors: got=%v ref=%v", label, a, gerr, rerr)
			}
			if gok != rok || gc != rc {
				t.Fatalf("%s: BestCost(%d) mismatch: got=(%d,%v) want=(%d,%v)", label, a, gc, gok, rc, rok)
			}
			if gok {
				edag, pdag, err := gotExt.ExplainExtraction(a)
				if err != nil {
					t.Fatalf("%s: ExplainExtraction(%d) failed: %v", label, a, err)
				}
				if err := got.ValidateExtractionProof(edag, pdag); err != nil {
					t.Fatalf("%s: ValidateExtractionProof(%d) failed: %v", label, a, err)
				}
				if edag.TotalCost != rc {
					t.Fatalf("%s: extracted TotalCost(%d)=%d != ref=%d", label, a, edag.TotalCost, rc)
				}
			}
		}
		for j := i + 1; j < len(trackedTerms); j++ {
			b := trackedTerms[j]
			if !ref.IsActiveTerm(b) {
				continue
			}
			gEq := got.Equivalent(a, b)
			rEq := ref.Equivalent(a, b)
			if gEq != rEq {
				t.Fatalf("%s: Equivalent(%d,%d) mismatch: got=%v want=%v", label, a, b, gEq, rEq)
			}
			if gEq {
				dag, err := got.ExplainDAG(a, b)
				if err != nil {
					t.Fatalf("%s: ExplainDAG(%d,%d) failed on surviving equivalence: %v", label, a, b, err)
				}
				if err := got.ValidateProofDAG(dag); err != nil {
					t.Fatalf("%s: ValidateProofDAG(%d,%d) failed: %v", label, a, b, err)
				}
			}
		}
	}
}

func TestOptimisticCommitZeroResaturation(t *testing.T) {
	cfg := Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: 0.35}
	e := NewEngine(cfg)
	for _, r := range standardAdversarialRules() {
		e.AddRule(r)
	}
	ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer ext.Close()

	a := e.InternConst(opEntity, "a")
	b := e.InternConst(opEntity, "b")
	c := e.InternConst(opEntity, "c")
	fa := e.InternApp(opF, a)
	fb := e.InternApp(opF, b)
	fc := e.InternApp(opF, c)
	gfa := e.InternApp(opG, fa)
	gfc := e.InternApp(opG, fc)

	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {
			Terms:  []RawID{a, b, c, fa, fb, fc, gfa, gfc},
			Unions: []UnionPair{{a, b}},
		},
	})
	if err := ext.Sync(); err != nil {
		t.Fatalf("initial ext.Sync failed: %v", err)
	}
	if !e.Equivalent(fa, fb) {
		t.Fatalf("expected base congruence fa == fb")
	}
	if e.Equivalent(gfa, gfc) {
		t.Fatalf("did not expect gfa == gfc before speculation")
	}

	// Open speculative epoch and merge b == c (propagates fa == fb == fc and gfa == gfc!).
	sp := e.BeginSpeculative()
	if sp.ID() == 0 || !sp.IsActive() || sp.State() != SpeculativeActive {
		t.Fatalf("unexpected initial speculative epoch state: id=%d state=%v", sp.ID(), sp.State())
	}
	if err := sp.Merge(b, c); err != nil {
		t.Fatalf("sp.Merge(b, c) failed: %v", err)
	}
	if !e.Equivalent(a, c) || !e.Equivalent(gfa, gfc) {
		t.Fatalf("expected speculative transitive + congruence equivalences while active")
	}
	if err := ext.Sync(); err != nil {
		t.Fatalf("speculative ext.Sync failed: %v", err)
	}

	// Verify base edge (b, c) carries the active speculative epoch tag.
	bcEdge, ok := e.baseUnionEdge[canonicalUnionPair(b, c)]
	if !ok {
		t.Fatalf("expected live base union edge for speculative merge (b, c)")
	}
	if gotTag := e.EdgeSpeculativeEpoch(bcEdge); gotTag != sp.ID() {
		t.Fatalf("EdgeSpeculativeEpoch(bcEdge) = %d, want %d", gotTag, sp.ID())
	}
	prov, ok := e.EdgeProvenance(bcEdge)
	if !ok || prov.SpeculativeEpoch != sp.ID() {
		t.Fatalf("EdgeProvenance(bcEdge).SpeculativeEpoch = %d (ok=%v), want %d", prov.SpeculativeEpoch, ok, sp.ID())
	}

	// Capture counters BEFORE CommitSpeculative to assert LITERALLY ZERO re-saturation.
	statsBefore := e.Stats()
	extStatsBefore := ext.Stats()
	epochBefore := e.Epoch()

	if err := e.CommitSpeculative(sp); err != nil {
		t.Fatalf("CommitSpeculative failed: %v", err)
	}

	statsAfter := e.Stats()
	extStatsAfter := ext.Stats()
	if statsAfter.TotalApplies != statsBefore.TotalApplies ||
		statsAfter.Merges != statsBefore.Merges ||
		statsAfter.Splits != statsBefore.Splits ||
		statsAfter.Phase2EdgeRescues != statsBefore.Phase2EdgeRescues ||
		e.Epoch() != epochBefore {
		t.Fatalf("CommitSpeculative triggered unexpected re-saturation: before=%+v after=%+v", statsBefore, statsAfter)
	}
	if extStatsAfter != extStatsBefore {
		t.Fatalf("CommitSpeculative dirtied attached Extractor: before=%+v after=%+v", extStatsBefore, extStatsAfter)
	}
	if sp.State() != SpeculativeCommitted || sp.IsActive() {
		t.Fatalf("expected SpeculativeCommitted after Commit, got %v", sp.State())
	}
	if gotTag := e.EdgeSpeculativeEpoch(bcEdge); gotTag != 0 {
		t.Fatalf("promoted edge still carries speculative tag %d after commit, want 0", gotTag)
	}
	if len(e.ActiveSpeculativeEpochs()) != 0 {
		t.Fatalf("expected 0 active speculative epochs after commit, got %v", e.ActiveSpeculativeEpochs())
	}
	if ss := e.SpeculativeStats(); ss.Commits != 1 || ss.ZeroResatCommits != 1 {
		t.Fatalf("unexpected SpeculativeStats after commit: %+v", ss)
	}

	// Verify exact survival of committed derivations even across a clean RebuildFromBase.
	fpAfterCommit := EngineFingerprint(t, e, allAdvRels)
	e.RebuildFromBase()
	fpAfterRebuild := EngineFingerprint(t, e, allAdvRels)
	if diff := fpAfterCommit.Diff(fpAfterRebuild); diff != "" {
		t.Fatalf("committed state drifted after RebuildFromBase:%s", diff)
	}
	if err := e.CheckInvariants(); err != nil {
		t.Fatalf("CheckInvariants after commit+rebuild failed: %v", err)
	}
}

func TestOptimisticRollbackExactRestorationAndMSFCost(t *testing.T) {
	cfg := Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: 0.35}
	e := NewEngine(cfg)
	extSize := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer extSize.Close()
	extDepth := NewExtractor(e, ExtractorConfig{Cost: AstDepthCost})
	defer extDepth.Close()

	// Base graph: leaf x (cost 1), leaf cheap (cost 1), composite f(x) (cost 2), g(f(x)) (cost 3),
	// and base equivalence f(x) == f(y) via x == y.
	x := e.InternConst(opEntity, "x")
	y := e.InternConst(opEntity, "y")
	cheap := e.InternConst(opEntity, "cheap_shortcut")
	fx := e.InternApp(opF, x)
	fy := e.InternApp(opF, y)
	gfx := e.InternApp(opG, fx)
	deep := e.InternApp(opWrap, gfx)
	specOnly := e.InternApp(opF, cheap) // never added to base EDB!

	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {
			Terms:  []RawID{x, y, cheap, fx, fy, gfx, deep},
			Unions: []UnionPair{{x, y}},
		},
	})
	baseFP := EngineFingerprint(t, e, allAdvRels)
	baseSizeCost, ok, err := extSize.BestCost(deep)
	if err != nil || !ok || baseSizeCost != 4 {
		t.Fatalf("expected base AstSizeCost(deep)=4, got (%d,%v,%v)", baseSizeCost, ok, err)
	}
	baseDepthCost, ok, err := extDepth.BestCost(deep)
	if err != nil || !ok || baseDepthCost != 4 {
		t.Fatalf("expected base AstDepthCost(deep)=4, got (%d,%v,%v)", baseDepthCost, ok, err)
	}

	// Speculatively merge deep == cheap AND activate specOnly == fx (collapsing cost of deep from 4 -> 1!).
	sp := e.BeginSpeculative()
	if err := sp.Merge(deep, cheap); err != nil {
		t.Fatalf("sp.Merge(deep, cheap) failed: %v", err)
	}
	if err := sp.Merge(specOnly, fx); err != nil {
		t.Fatalf("sp.Merge(specOnly, fx) failed: %v", err)
	}

	specCost, ok, err := extSize.BestCost(deep)
	if err != nil || !ok || specCost != 1 {
		t.Fatalf("expected speculative AstSizeCost(deep)=1, got (%d,%v,%v)", specCost, ok, err)
	}
	if !e.IsActiveTerm(specOnly) {
		t.Fatalf("expected specOnly active during speculation")
	}

	// Roll back speculative epoch -> MUST restore exact base equivalence, deactivate specOnly,
	// preserve base x == y / fx == fy, and restore exact MSF extraction costs (4 and 4)!
	if err := sp.Rollback(); err != nil {
		t.Fatalf("sp.Rollback failed: %v", err)
	}
	if err := e.CheckInvariants(); err != nil {
		t.Fatalf("CheckInvariants after rollback failed: %v", err)
	}
	if err := extSize.CheckInvariants(); err != nil {
		t.Fatalf("extSize.CheckInvariants after rollback failed: %v", err)
	}
	if err := extDepth.CheckInvariants(); err != nil {
		t.Fatalf("extDepth.CheckInvariants after rollback failed: %v", err)
	}

	afterFP := EngineFingerprint(t, e, allAdvRels)
	if diff := baseFP.Diff(afterFP); diff != "" {
		t.Fatalf("state after rollback differs from pre-speculation base:%s", diff)
	}
	if e.IsActiveTerm(specOnly) {
		t.Fatalf("speculative-only term specOnly leaked active after rollback")
	}
	if !e.Equivalent(x, y) || !e.Equivalent(fx, fy) {
		t.Fatalf("base equivalence x==y / fx==fy damaged by speculative rollback")
	}
	if e.Equivalent(deep, cheap) {
		t.Fatalf("speculative equivalence deep==cheap leaked after rollback")
	}
	if _, err := e.ExplainDAG(deep, cheap); !errors.Is(err, ErrDisconnected) {
		t.Fatalf("expected ErrDisconnected explaining rolled-back pair, got %v", err)
	}

	restoredSize, ok, err := extSize.BestCost(deep)
	if err != nil || !ok || restoredSize != baseSizeCost {
		t.Fatalf("restored AstSizeCost(deep)=(%d,%v,%v), want %d", restoredSize, ok, err, baseSizeCost)
	}
	restoredDepth, ok, err := extDepth.BestCost(deep)
	if err != nil || !ok || restoredDepth != baseDepthCost {
		t.Fatalf("restored AstDepthCost(deep)=(%d,%v,%v), want %d", restoredDepth, ok, err, baseDepthCost)
	}
	edag, pdag, err := extSize.ExplainExtraction(deep)
	if err != nil {
		t.Fatalf("ExplainExtraction(deep) after rollback failed: %v", err)
	}
	if err := e.ValidateExtractionProof(edag, pdag); err != nil {
		t.Fatalf("ValidateExtractionProof(deep) after rollback failed: %v", err)
	}
}

func TestOptimisticFailClosedLifecycle(t *testing.T) {
	cfg := Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: 0.35}
	e := NewEngine(cfg)
	other := NewEngine(cfg)

	a := e.InternConst(opEntity, "a")
	b := e.InternConst(opEntity, "b")
	c := e.InternConst(opEntity, "c")
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {Terms: []RawID{a, b, c}},
	})

	// 1. Nil epoch & wrong engine must fail closed.
	var nilSp *SpeculativeEpoch
	if err := e.CommitSpeculative(nilSp); !errors.Is(err, ErrNilSpeculativeEpoch) {
		t.Fatalf("CommitSpeculative(nil) = %v, want ErrNilSpeculativeEpoch", err)
	}
	if err := e.RollbackSpeculative(nilSp); !errors.Is(err, ErrNilSpeculativeEpoch) {
		t.Fatalf("RollbackSpeculative(nil) = %v, want ErrNilSpeculativeEpoch", err)
	}
	if err := nilSp.Merge(a, b); !errors.Is(err, ErrNilSpeculativeEpoch) {
		t.Fatalf("nilSp.Merge = %v, want ErrNilSpeculativeEpoch", err)
	}

	otherSp := other.BeginSpeculative()
	if err := e.CommitSpeculative(otherSp); !errors.Is(err, ErrSpeculativeWrongEngine) {
		t.Fatalf("CommitSpeculative(wrong engine) = %v, want ErrSpeculativeWrongEngine", err)
	}
	if err := e.RollbackSpeculative(otherSp); !errors.Is(err, ErrSpeculativeWrongEngine) {
		t.Fatalf("RollbackSpeculative(wrong engine) = %v, want ErrSpeculativeWrongEngine", err)
	}

	// 2. Double rollback & commit-after-rollback must fail closed with ZERO state corruption.
	sp1 := e.BeginSpeculative()
	if err := sp1.Merge(a, b); err != nil {
		t.Fatalf("sp1.Merge(a, b) failed: %v", err)
	}
	if err := sp1.Rollback(); err != nil {
		t.Fatalf("first sp1.Rollback failed: %v", err)
	}
	fpAfterRoll := EngineFingerprint(t, e, allAdvRels)

	if err := sp1.Rollback(); !errors.Is(err, ErrSpeculativeAlreadyRolled) {
		t.Fatalf("double rollback returned %v, want ErrSpeculativeAlreadyRolled", err)
	}
	if err := sp1.Commit(); !errors.Is(err, ErrSpeculativeAlreadyRolled) {
		t.Fatalf("commit-after-rollback returned %v, want ErrSpeculativeAlreadyRolled", err)
	}
	if err := sp1.Merge(b, c); !errors.Is(err, ErrSpeculativeAlreadyRolled) {
		t.Fatalf("merge-after-rollback returned %v, want ErrSpeculativeAlreadyRolled", err)
	}
	if diff := fpAfterRoll.Diff(EngineFingerprint(t, e, allAdvRels)); diff != "" {
		t.Fatalf("failed post-rollback transitions mutated engine state:%s", diff)
	}

	// 3. Rollback-after-commit & double commit must fail closed with ZERO state corruption.
	sp2 := e.BeginSpeculative()
	if err := sp2.Merge(a, b); err != nil {
		t.Fatalf("sp2.Merge(a, b) failed: %v", err)
	}
	if err := sp2.Commit(); err != nil {
		t.Fatalf("first sp2.Commit failed: %v", err)
	}
	fpAfterCommit := EngineFingerprint(t, e, allAdvRels)

	if err := sp2.Rollback(); !errors.Is(err, ErrSpeculativeAlreadyCommitted) {
		t.Fatalf("rollback-after-commit returned %v, want ErrSpeculativeAlreadyCommitted", err)
	}
	if err := sp2.Commit(); !errors.Is(err, ErrSpeculativeAlreadyCommitted) {
		t.Fatalf("double commit returned %v, want ErrSpeculativeAlreadyCommitted", err)
	}
	if err := sp2.AssertFact(makeFact(relEdge, a, c)); !errors.Is(err, ErrSpeculativeAlreadyCommitted) {
		t.Fatalf("assert-after-commit returned %v, want ErrSpeculativeAlreadyCommitted", err)
	}
	if diff := fpAfterCommit.Diff(EngineFingerprint(t, e, allAdvRels)); diff != "" {
		t.Fatalf("failed post-commit transitions mutated engine state:%s", diff)
	}
	if !e.Equivalent(a, b) {
		t.Fatalf("committed equivalence a==b lost after failed rollback-after-commit")
	}

	// 4. Invalid inputs inside an active epoch must fail closed with ZERO partial mutation.
	sp3 := e.BeginSpeculative()
	if err := sp3.Merge(a, RawID(99999)); !errors.Is(err, ErrSpeculativeInvalidTerm) {
		t.Fatalf("invalid term merge returned %v, want ErrSpeculativeInvalidTerm", err)
	}
	if err := sp3.Apply(FileSnapshot{
		Unions:   []UnionPair{{b, c}}, // valid union paired with invalid lattice!
		Lattices: []LatticeContrib{{Lat: MaxLattices, Target: b, Bits: 1}},
	}); !errors.Is(err, ErrSpeculativeInvalidLattice) {
		t.Fatalf("invalid lattice Apply returned %v, want ErrSpeculativeInvalidLattice", err)
	}
	// Confirm the valid union (b, c) in the rejected batch was NOT partially applied!
	if e.Equivalent(b, c) {
		t.Fatalf("rejected batch partially applied union (b, c)")
	}
	if err := sp3.Rollback(); err != nil {
		t.Fatalf("clean rollback of empty sp3 failed: %v", err)
	}
	if err := e.CheckInvariants(); err != nil {
		t.Fatalf("CheckInvariants after fail-closed suite failed: %v", err)
	}
}

func TestOptimisticNestedAndInterleavedEpochs(t *testing.T) {
	cfg := Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: 0.35}
	e := NewEngine(cfg)
	ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer ext.Close()

	a := e.InternConst(opEntity, "a")
	b := e.InternConst(opEntity, "b")
	c := e.InternConst(opEntity, "c")
	d := e.InternConst(opEntity, "d")
	fa := e.InternApp(opF, a)
	fb := e.InternApp(opF, b)
	fc := e.InternApp(opF, c)
	fd := e.InternApp(opF, d)

	// Base asserts only a == b.
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {
			Terms:  []RawID{a, b, c, d, fa, fb, fc, fd},
			Unions: []UnionPair{{a, b}},
		},
	})

	// Interleaved epochs with overlapping assertions:
	//   ep1 asserts (a, b) [overlaps base!], (b, c) [overlaps ep2!], and (a, d) [unique to ep1]
	//   ep2 asserts (b, c) [overlaps ep1!] and (c, d) -> wait: use distinct d to test exact survival!
	ep1 := e.BeginSpeculative()
	if err := ep1.Merge(a, b); err != nil {
		t.Fatalf("ep1.Merge(a,b): %v", err)
	}
	if err := ep1.Merge(b, c); err != nil {
		t.Fatalf("ep1.Merge(b,c): %v", err)
	}

	ep2 := e.BeginSpeculative()
	if err := ep2.Merge(b, c); err != nil {
		t.Fatalf("ep2.Merge(b,c): %v", err)
	}
	if err := ep2.Merge(c, d); err != nil {
		t.Fatalf("ep2.Merge(c,d): %v", err)
	}

	if active := e.ActiveSpeculativeEpochs(); len(active) != 2 || active[0] != ep1.ID() || active[1] != ep2.ID() {
		t.Fatalf("ActiveSpeculativeEpochs = %v, want [%d %d]", active, ep1.ID(), ep2.ID())
	}
	if !e.Equivalent(fa, fd) {
		t.Fatalf("expected fa == fd while ep1+ep2 active")
	}

	// Interleaved rollback: roll back OUTER ep1 FIRST while INNER ep2 stays active!
	if err := ep1.Rollback(); err != nil {
		t.Fatalf("outer ep1.Rollback failed: %v", err)
	}
	// Base (a, b) + ep2 (b, c) and (c, d) MUST all survive!
	if !e.Equivalent(a, b) || !e.Equivalent(b, c) || !e.Equivalent(c, d) || !e.Equivalent(fa, fd) {
		t.Fatalf("expected base + ep2 equivalences to survive outer ep1 rollback")
	}
	// And the surviving edge (b, c) (originally allocated by ep1) must now carry ep2's tag!
	bcEdge := e.baseUnionEdge[canonicalUnionPair(b, c)]
	if gotTag := e.EdgeSpeculativeEpoch(bcEdge); gotTag != ep2.ID() {
		t.Fatalf("overlapping edge (b, c) tag after ep1 rollback = %d, want ep2=%d", gotTag, ep2.ID())
	}

	// Nested epoch ep3 inside ep2: add conflicting lattice, then roll back ep3 before committing ep2.
	ep3 := e.BeginSpeculative()
	if err := ep3.AssertLattice(LatticeContrib{Lat: latType, Target: a, Bits: bitInt | bitStr}); err != nil {
		t.Fatalf("ep3.AssertLattice failed: %v", err)
	}
	if err := ep3.Rollback(); err != nil {
		t.Fatalf("ep3.Rollback failed: %v", err)
	}
	if e.LatticeValue(latType, a) != 0 {
		t.Fatalf("expected lattice on a restored to 0 after ep3 rollback, got 0x%x", e.LatticeValue(latType, a))
	}

	// Now roll back ep2 -> ONLY base (a, b) / (fa, fb) may survive!
	if err := ep2.Rollback(); err != nil {
		t.Fatalf("ep2.Rollback failed: %v", err)
	}
	if !e.Equivalent(a, b) || !e.Equivalent(fa, fb) {
		t.Fatalf("base equivalence lost after all speculative rollbacks")
	}
	if e.Equivalent(b, c) || e.Equivalent(c, d) || e.Equivalent(fa, fc) || e.Equivalent(fa, fd) {
		t.Fatalf("speculative equivalence leaked after all epochs rolled back")
	}
	if err := e.CheckInvariants(); err != nil {
		t.Fatalf("CheckInvariants failed: %v", err)
	}
	if err := ext.CheckInvariants(); err != nil {
		t.Fatalf("ext.CheckInvariants failed: %v", err)
	}
}

func TestOptimisticAdversarialGhostCycleRollback(t *testing.T) {
	// Adversarial ghost-cycle trap:
	//   Rule R_inject: inj(x) == inj(y) => union(x, y)
	//   Terms: a, b, inj(a), inj(b), f(a), f(b), g(inj(a)), g(inj(b))
	//   Speculatively assert union(a, b):
	//     rank 0: base(a, b)
	//     rank 1: cong(inj(a), inj(b)) and cong(f(a), f(b))
	//     rank 2: rule injective_inj derives union(a, b) from inj(a) == inj(b)!!
	//   A naive decremental engine would let rule(a, b) and cong(inj(a), inj(b)) sustain
	//   each other as an ungrounded ghost cycle after rolling back speculative base(a, b)!
	cfg := Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: 0.35}
	e := NewEngine(cfg)
	ref := NewEngine(cfg)
	for _, r := range standardAdversarialRules() {
		e.AddRule(r)
		ref.AddRule(r)
	}
	ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer ext.Close()
	refExt := NewExtractor(ref, ExtractorConfig{Cost: AstSizeCost})
	defer refExt.Close()

	buildBase := func(eng *Engine) (RawID, RawID, RawID, RawID, RawID, RawID, RawID, RawID) {
		a := eng.InternConst(opEntity, "ghost_a")
		b := eng.InternConst(opEntity, "ghost_b")
		injA := eng.InternApp(opInj, a)
		injB := eng.InternApp(opInj, b)
		fA := eng.InternApp(opF, a)
		fB := eng.InternApp(opF, b)
		gInjA := eng.InternApp(opG, injA)
		gInjB := eng.InternApp(opG, injB)
		eng.ApplyFileEdits(nil, map[FileID]FileSnapshot{
			1: {
				Terms: []RawID{a, b, injA, injB, fA, fB, gInjA, gInjB},
				Facts: []FactKey{
					makeFact(relEdge, a, fA),
					makeFact(relEdge, fB, b),
				},
			},
		})
		return a, b, injA, injB, fA, fB, gInjA, gInjB
	}

	a, b, injA, injB, fA, fB, gInjA, gInjB := buildBase(e)
	buildBase(ref)
	tracked := []RawID{a, b, injA, injB, fA, fB, gInjA, gInjB}

	// Speculative merge triggers mutual congruence + injective-rule cycle + cyclic Path(a, b)!
	sp := e.BeginSpeculative()
	if err := sp.Merge(a, b); err != nil {
		t.Fatalf("sp.Merge(a, b) failed: %v", err)
	}
	if !e.Equivalent(injA, injB) || !e.Equivalent(fA, fB) || !e.Equivalent(gInjA, gInjB) {
		t.Fatalf("expected full congruence cascade while speculative merge active")
	}
	if !e.HasFact(makeFact(relPath, a, b)) {
		t.Fatalf("expected transitive Path(a, b) derived via speculative equivalence fA == fB")
	}

	// Roll back speculative merge -> DRed MUST collapse the entire ghost cycle to zero leaks!
	if err := sp.Rollback(); err != nil {
		t.Fatalf("sp.Rollback failed: %v", err)
	}
	if e.Equivalent(a, b) || e.Equivalent(injA, injB) || e.Equivalent(fA, fB) || e.Equivalent(gInjA, gInjB) {
		t.Fatalf("ghost cycle leaked after speculative rollback!")
	}
	if e.HasFact(makeFact(relPath, a, b)) {
		t.Fatalf("ghost Path(a, b) leaked after speculative rollback!")
	}
	assertEngineParityWithCleanRef(t, "after_ghost_cycle_rollback", e, ext, ref, refExt, allAdvRels, tracked)
}

func TestOptimisticAdversarialStaleDefeaterTMSRollback(t *testing.T) {
	// Adversarial 2-pass stratified TMS stale-defeater test under speculative retraction:
	//   Stratum-0 support:   Seed(x)          (base EDB)
	//   Stratum-0 defeater:  HasConflict(x)   (derived via monotone rule when bitInt & bitStr meet!)
	//   Stratum-1 predicate: Open(x) := HasFact(Seed(x)) && !HasFact(HasConflict(x))
	cfg := Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: 0.35}
	e := NewEngine(cfg)
	for _, r := range standardAdversarialRules() {
		e.AddRule(r)
	}
	// Add rule: bitConflict on latType => HasConflict(x) (Stratum-0 monotone defeater).
	e.AddRule(Rule{
		Name: "derive_defeater_has_conflict",
		Body: []BodyAtom{
			{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitConflict},
		},
		Actions: []HeadAction{
			{Kind: ActionFact, Rel: relHasConflict, Arity: 1, Vars: [5]uint8{0}},
		},
	})

	evalStratum1Open := func(target RawID) bool {
		supported := e.HasFact(makeFact(relSeed, target))
		defeated := e.HasFact(makeFact(relHasConflict, target))
		return supported && !defeated
	}

	conj := e.InternConst(opEntity, "conjecture_P")
	witness := e.InternConst(opEntity, "speculative_counterexample_alias")
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {
			Terms:    []RawID{conj, witness},
			Facts:    []FactKey{makeFact(relSeed, conj)},
			Lattices: []LatticeContrib{{Lat: latType, Target: conj, Bits: bitInt}},
		},
	})

	if !evalStratum1Open(conj) {
		t.Fatalf("expected conjecture_P OPEN before speculation")
	}

	// Speculative epoch introduces a conflicting hypothesis (bitStr on witness + Merge(conj, witness))
	// causing Stratum-0 defeater HasConflict(conj) to fire and Stratum-1 Open(conj) to flip FALSE!
	sp := e.BeginSpeculative()
	if err := sp.Apply(FileSnapshot{
		Unions:   []UnionPair{{conj, witness}},
		Lattices: []LatticeContrib{{Lat: latType, Target: witness, Bits: bitStr}},
	}); err != nil {
		t.Fatalf("speculative defeater injection failed: %v", err)
	}
	if !e.HasFact(makeFact(relHasConflict, conj)) {
		t.Fatalf("expected Stratum-0 defeater HasConflict(conj) active during speculation")
	}
	if evalStratum1Open(conj) {
		t.Fatalf("expected Stratum-1 Open(conj) DEFEATED during speculation")
	}

	// Rollback speculative hypothesis -> DRed MUST erase speculative defeater so Stratum-1 restores OPEN!
	if err := sp.Rollback(); err != nil {
		t.Fatalf("sp.Rollback failed: %v", err)
	}
	if e.HasFact(makeFact(relHasConflict, conj)) {
		t.Fatalf("STALE DEFEATER LEAK: HasConflict(conj) survived speculative rollback!")
	}
	if (e.LatticeValue(latType, conj) & bitConflict) != 0 {
		t.Fatalf("STALE LATTICE LEAK: bitConflict survived speculative rollback!")
	}
	if !evalStratum1Open(conj) {
		t.Fatalf("Stratum-1 Open(conj) failed to restore TRUE after speculative defeater retraction!")
	}
	if err := e.CheckInvariants(); err != nil {
		t.Fatalf("CheckInvariants failed after TMS defeater rollback: %v", err)
	}
}

func TestOptimisticDifferentialOracleRandomized(t *testing.T) {
	// Differential oracle across multiple deterministic seeds:
	// Interleaves base file inserts/edits/deletions, speculative epochs (up to 3 concurrent),
	// speculative merges/facts/lattices/conflicting assumptions, commits, and rollbacks.
	// At EVERY step, compares the live incremental Engine + Extractor against a clean reference
	// Engine built strictly from the active committed base files + currently active speculative epochs!
	seeds := []int64{20261227, 424242, 987654321}
	for _, seed := range seeds {
		t.Run(fmt.Sprintf("seed_%d", seed), func(t *testing.T) {
			rng := rand.New(rand.NewSource(seed))
			cfg := Config{PromoteThreshold: 12, DemoteThreshold: 6, CircuitBreakerFrac: 0.35}
			e := NewEngine(cfg)
			rules := standardAdversarialRules()
			rules = append(rules, Rule{
				Name: "conflict_fact_lift",
				Body: []BodyAtom{
					{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitConflict},
				},
				Actions: []HeadAction{
					{Kind: ActionFact, Rel: relHasConflict, Arity: 1, Vars: [5]uint8{0}},
				},
			})
			for _, r := range rules {
				e.AddRule(r)
			}
			ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
			defer ext.Close()

			// Pre-intern a rich pool of constants and composite terms so RawIDs align identically.
			const numConst = 12
			consts := make([]RawID, numConst)
			for i := 0; i < numConst; i++ {
				consts[i] = e.InternConst(opEntity, fmt.Sprintf("c%d", i))
			}
			var allTerms []RawID
			allTerms = append(allTerms, consts...)
			for i := 0; i < numConst; i++ {
				allTerms = append(allTerms, e.InternApp(opF, consts[i]))
				allTerms = append(allTerms, e.InternApp(opInj, consts[i]))
			}
			for i := 0; i < numConst-1; i++ {
				allTerms = append(allTerms, e.InternApp(opPair, consts[i], consts[i+1]))
			}

			// Mirror exact committed + active-speculative snapshot table for the clean reference.
			baseFiles := make(map[FileID]FileSnapshot)
			committedSpecs := make(map[FileID]FileSnapshot)
			nextCommittedRefFID := FileID(10000)
			type liveSpecRec struct {
				sp     *SpeculativeEpoch
				refFID FileID
			}
			var activeSpecs []liveSpecRec

			buildCleanRef := func() (*Engine, *Extractor) {
				ref := NewEngine(cfg)
				for _, r := range rules {
					ref.AddRule(r)
				}
				// Mirror exact intern table in identical RawID order.
				for _, id := range allTerms {
					tk, _ := e.TermOf(id)
					if tk.Arity == 0 {
						ref.InternConst(tk.Op, tk.ConstKey)
					} else {
						ref.InternApp(tk.Op, tk.Children[:tk.Arity]...)
					}
				}
				combined := make(map[FileID]FileSnapshot, len(baseFiles)+len(committedSpecs)+len(activeSpecs))
				for fid, snap := range baseFiles {
					combined[fid] = snap
				}
				for fid, snap := range committedSpecs {
					combined[fid] = snap
				}
				for _, rec := range activeSpecs {
					combined[rec.refFID] = rec.sp.Snapshot()
				}
				if len(combined) > 0 {
					ref.ApplyFileEdits(nil, combined)
				}
				refExt := NewExtractor(ref, ExtractorConfig{Cost: AstSizeCost})
				return ref, refExt
			}

			randSnap := func(maxUnions, maxFacts, maxLats int) FileSnapshot {
				var s FileSnapshot
				nt := 1 + rng.Intn(4)
				for i := 0; i < nt; i++ {
					s.Terms = append(s.Terms, allTerms[rng.Intn(len(allTerms))])
				}
				nu := rng.Intn(maxUnions + 1)
				for i := 0; i < nu; i++ {
					s.Unions = append(s.Unions, UnionPair{
						A: allTerms[rng.Intn(len(allTerms))],
						B: allTerms[rng.Intn(len(allTerms))],
					})
				}
				nf := rng.Intn(maxFacts + 1)
				for i := 0; i < nf; i++ {
					rel := relEdge
					if rng.Intn(3) == 0 {
						rel = relSameWire
					}
					s.Facts = append(s.Facts, makeFact(rel, allTerms[rng.Intn(len(allTerms))], allTerms[rng.Intn(len(allTerms))]))
				}
				nl := rng.Intn(maxLats + 1)
				bitsChoices := []uint64{bitInt, bitStr, bitBool}
				for i := 0; i < nl; i++ {
					s.Lattices = append(s.Lattices, LatticeContrib{
						Lat:    latType,
						Target: allTerms[rng.Intn(len(allTerms))],
						Bits:   bitsChoices[rng.Intn(len(bitsChoices))],
					})
				}
				return s
			}

			// Seed 4 base files.
			for fid := FileID(1); fid <= 4; fid++ {
				snap := randSnap(3, 3, 2)
				baseFiles[fid] = snap
			}
			e.ApplyFileEdits(nil, baseFiles)

			const totalSteps = 80
			for step := 0; step < totalSteps; step++ {
				action := rng.Intn(100)
				switch {
				case action < 20:
					// Base file upsert or delete.
					fid := FileID(1 + rng.Intn(6))
					if rng.Intn(3) == 0 {
						delete(baseFiles, fid)
						e.DeleteFile(fid)
					} else {
						snap := randSnap(2, 2, 2)
						baseFiles[fid] = snap
						e.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: snap})
					}

				case action < 45 && len(activeSpecs) < 3:
					// Begin a new speculative epoch and immediately apply merges/assumptions.
					sp := e.BeginSpeculative()
					refFID := nextCommittedRefFID
					nextCommittedRefFID++
					if err := sp.Apply(randSnap(3, 2, 2)); err != nil {
						t.Fatalf("step %d: sp.Apply failed: %v", step, err)
					}
					activeSpecs = append(activeSpecs, liveSpecRec{sp: sp, refFID: refFID})

				case action < 70 && len(activeSpecs) > 0:
					// Add another speculative merge or conflicting assumption to a live epoch.
					idx := rng.Intn(len(activeSpecs))
					sp := activeSpecs[idx].sp
					if rng.Intn(2) == 0 {
						a := allTerms[rng.Intn(len(allTerms))]
						b := allTerms[rng.Intn(len(allTerms))]
						if err := sp.Merge(a, b); err != nil {
							t.Fatalf("step %d: sp.Merge failed: %v", step, err)
						}
					} else {
						if err := sp.Apply(randSnap(2, 2, 2)); err != nil {
							t.Fatalf("step %d: sp.Apply delta failed: %v", step, err)
						}
					}

				case action < 90 && len(activeSpecs) > 0:
					// Roll back a random live speculative epoch (tests both LIFO and interleaved rollback!).
					idx := rng.Intn(len(activeSpecs))
					rec := activeSpecs[idx]
					if err := rec.sp.Rollback(); err != nil {
						t.Fatalf("step %d: Rollback failed: %v", step, err)
					}
					activeSpecs = append(activeSpecs[:idx], activeSpecs[idx+1:]...)

				case len(activeSpecs) > 0:
					// Commit a random live speculative epoch (zero re-saturation!).
					idx := rng.Intn(len(activeSpecs))
					rec := activeSpecs[idx]
					beforeApplies := e.Stats().TotalApplies
					if err := rec.sp.Commit(); err != nil {
						t.Fatalf("step %d: Commit failed: %v", step, err)
					}
					if e.Stats().TotalApplies != beforeApplies {
						t.Fatalf("step %d: Commit triggered re-saturation!", step)
					}
					committedSpecs[rec.refFID] = rec.sp.Snapshot()
					activeSpecs = append(activeSpecs[:idx], activeSpecs[idx+1:]...)
				}

				// Verify exact parity on every step against a freshly constructed clean reference!
				ref, refExt := buildCleanRef()
				assertEngineParityWithCleanRef(
					t,
					fmt.Sprintf("seed=%d/step=%d/activeSpecs=%d", seed, step, len(activeSpecs)),
					e, ext, ref, refExt, allAdvRels, allTerms,
				)
				refExt.Close()
			}

			// Final sweep: roll back all remaining active speculative epochs and verify exact base parity!
			for len(activeSpecs) > 0 {
				rec := activeSpecs[len(activeSpecs)-1]
				activeSpecs = activeSpecs[:len(activeSpecs)-1]
				if err := rec.sp.Rollback(); err != nil {
					t.Fatalf("final rollback failed: %v", err)
				}
			}
			ref, refExt := buildCleanRef()
			defer refExt.Close()
			assertEngineParityWithCleanRef(t, fmt.Sprintf("seed=%d/final_clean_base", seed), e, ext, ref, refExt, allAdvRels, allTerms)
		})
	}
}

// =============================================================================
// Benchmark: Optimistic DRed Rollback vs Full Rebuild
// =============================================================================

func BenchmarkOptimisticRollbackVsFullRebuild(b *testing.B) {
	const nFiles = 300
	cfg := Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: 0.35}

	b.Run("OptimisticDRedRollback_300Files", func(b *testing.B) {
		e := NewEngine(cfg)
		w := setupModularWorkload(e, nFiles)
		ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
		defer ext.Close()
		if err := ext.Sync(); err != nil {
			b.Fatalf("initial ext.Sync: %v", err)
		}

		// Pick two distinct DTO records from separate files to speculatively merge + conflict, then roll back.
		rA := w.snaps[FileID(10)].Terms[0]
		rB := w.snaps[FileID(20)].Terms[0]
		fID := w.snaps[FileID(10)].Terms[1]

		b.ReportAllocs()
		for b.Loop() {
			sp := e.BeginSpeculative()
			if err := sp.Apply(FileSnapshot{
				Unions:   []UnionPair{{rA, rB}},
				Lattices: []LatticeContrib{{Lat: latType, Target: fID, Bits: bitStr}},
			}); err != nil {
				b.Fatalf("speculative apply: %v", err)
			}
			// Check speculative conflict discovery + extraction cost before rolling back.
			if !e.HasFact(makeFact(relHasConflict, fID)) {
				b.Fatalf("expected speculative conflict on fID")
			}
			if _, _, err := ext.BestCost(fID); err != nil {
				b.Fatalf("speculative BestCost: %v", err)
			}
			if err := sp.Rollback(); err != nil {
				b.Fatalf("rollback: %v", err)
			}
			if _, _, err := ext.BestCost(fID); err != nil {
				b.Fatalf("post-rollback BestCost: %v", err)
			}
		}
		b.ReportMetric(float64(e.Stats().LastAffectedNodes), "aff_nodes")
	})

	b.Run("FullRebuild_300Files", func(b *testing.B) {
		e := NewEngine(cfg)
		w := setupModularWorkload(e, nFiles)
		ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
		defer ext.Close()
		if err := ext.Sync(); err != nil {
			b.Fatalf("initial ext.Sync: %v", err)
		}

		rA := w.snaps[FileID(10)].Terms[0]
		rB := w.snaps[FileID(20)].Terms[0]
		fID := w.snaps[FileID(10)].Terms[1]
		const specFID FileID = 999999

		b.ReportAllocs()
		for b.Loop() {
			// Apply speculative hypothesis, check conflict & extraction, then remove & full rebuild!
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				specFID: {
					Unions:   []UnionPair{{rA, rB}},
					Lattices: []LatticeContrib{{Lat: latType, Target: fID, Bits: bitStr}},
				},
			})
			if !e.HasFact(makeFact(relHasConflict, fID)) {
				b.Fatalf("expected speculative conflict on fID")
			}
			if _, _, err := ext.BestCost(fID); err != nil {
				b.Fatalf("speculative BestCost: %v", err)
			}
			e.DeleteFile(specFID)
			e.RebuildFromBase()
			if _, _, err := ext.BestCost(fID); err != nil {
				b.Fatalf("post-rebuild BestCost: %v", err)
			}
		}
	})
}
