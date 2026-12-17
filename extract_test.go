package egglog

import (
	"errors"
	"fmt"
	"math/rand"
	"strings"
	"testing"
)

func assertExtractorParity(t testing.TB, label string, e *Engine, ext *Extractor, cfg ExtractorConfig) {
	t.Helper()
	if err := ext.CheckInvariants(); err != nil {
		t.Fatalf("[%s] incremental CheckInvariants failed: %v", label, err)
	}
	fresh := NewExtractor(e, cfg)
	defer fresh.Close()
	if err := fresh.Sync(); err != nil {
		t.Fatalf("[%s] fresh Sync failed: %v", label, err)
	}
	if err := fresh.CheckInvariants(); err != nil {
		t.Fatalf("[%s] fresh CheckInvariants failed: %v", label, err)
	}

	for id := RawID(0); int(id) < len(e.terms); id++ {
		if !e.IsActiveTerm(id) {
			if _, ok, err := ext.BestCost(id); err != nil || ok {
				t.Fatalf("[%s] inactive term %d returned cost ok=%v err=%v", label, id, ok, err)
			}
			continue
		}
		incNode, incCost, incOK, err := ext.BestNode(id)
		if err != nil {
			t.Fatalf("[%s] inc BestNode(%d) err: %v", label, id, err)
		}
		refNode, refCost, refOK, err := fresh.BestNode(id)
		if err != nil {
			t.Fatalf("[%s] ref BestNode(%d) err: %v", label, id, err)
		}
		if incOK != refOK || incCost != refCost || incNode != refNode {
			t.Fatalf("[%s] term %d (class %d) parity MISMATCH: inc=(node=%d cost=%d ok=%v) want=(node=%d cost=%d ok=%v)",
				label, id, e.Find(id), incNode, incCost, incOK, refNode, refCost, refOK)
		}
		if incOK {
			incDAG, err := ext.Extract(id)
			if err != nil {
				t.Fatalf("[%s] inc Extract(%d) failed: %v", label, id, err)
			}
			refDAG, err := fresh.Extract(id)
			if err != nil {
				t.Fatalf("[%s] ref Extract(%d) failed: %v", label, id, err)
			}
			if !incDAG.Equal(refDAG) {
				t.Fatalf("[%s] Extract(%d) DAG mismatch: inc=%s (cost=%d) want=%s (cost=%d)",
					label, id, incDAG.Format(nil), incDAG.TotalCost, refDAG.Format(nil), refDAG.TotalCost)
			}
		} else {
			if _, err := ext.Extract(id); !errors.Is(err, ErrUnextractable) {
				t.Fatalf("[%s] unextractable term %d returned err=%v, want ErrUnextractable", label, id, err)
			}
		}
	}
}

func TestExtractBasicAndSynthesizedLeanProof(t *testing.T) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opF     OpID = 2
		opG     OpID = 3
		opH     OpID = 4
	)

	a := e.InternConst(opConst, "a")
	b := e.InternConst(opConst, "b")
	c := e.InternConst(opConst, "c")
	d := e.InternConst(opConst, "d")
	ga := e.InternApp(opG, a)
	hb := e.InternApp(opH, b)
	// f(g(a), h(b)) is interned; f(c, d) is NEVER interned in Engine!
	orig := e.InternApp(opF, ga, hb)

	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {
			Terms:  []RawID{a, b, c, d, ga, hb, orig},
			Unions: []UnionPair{{ga, c}, {hb, d}},
		},
	})

	ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer ext.Close()

	liveBefore := len(e.LiveTerms())
	epochBefore := e.Epoch()

	edag, pdag, err := ext.ExplainExtraction(orig)
	if err != nil {
		t.Fatalf("ExplainExtraction failed: %v", err)
	}
	// Extraction must be strictly read-only.
	if len(e.LiveTerms()) != liveBefore || e.Epoch() != epochBefore {
		t.Fatalf("ExplainExtraction mutated Engine: live %d->%d epoch %d->%d",
			liveBefore, len(e.LiveTerms()), epochBefore, e.Epoch())
	}

	opNames := map[OpID]string{opF: "f", opG: "g", opH: "h"}
	gotFmt := edag.Format(opNames)
	if gotFmt != "(f c d)" {
		t.Fatalf("extracted expr = %q, want %q", gotFmt, "(f c d)")
	}
	if edag.TotalCost != 3 || edag.TreeSize() != 3 || edag.Depth() != 2 {
		t.Fatalf("unexpected extracted metrics: cost=%d size=%d depth=%d", edag.TotalCost, edag.TreeSize(), edag.Depth())
	}
	if !IsSyntheticRaw(edag.Root().TermID) {
		t.Fatalf("expected synthetic root TermID for un-interned (f c d), got %d", edag.Root().TermID)
	}
	if err := e.ValidateExtractionProof(edag, pdag); err != nil {
		t.Fatalf("ValidateExtractionProof failed: %v", err)
	}

	leanSrc, err := EmitLeanProof(pdag, LeanEmitOptions{
		Namespace:   "DredExtractSynthTest",
		TheoremName: "orig_eq_f_c_d",
	})
	if err != nil {
		t.Fatalf("EmitLeanProof failed: %v", err)
	}
	if !strings.Contains(leanSrc, "synth_0") {
		t.Fatalf("expected synth_0 identifier in emitted Lean proof:\n%s", leanSrc)
	}
	if _, err := FindLeanBinary(); err == nil {
		res, err := VerifyLeanProof(leanSrc)
		if err != nil {
			t.Fatalf("VerifyLeanProof failed: %v\nstdout:\n%s\nstderr:\n%s\nsource:\n%s",
				err, res.Stdout, res.Stderr, leanSrc)
		}
		if res.HasSorryAx || !strings.Contains(res.Stdout, "does not depend on any axioms") {
			t.Fatalf("emitted extraction proof was not axiom-free:\n%s", res.Stdout)
		}
	}
	assertExtractorParity(t, "basic-synth", e, ext, ExtractorConfig{Cost: AstSizeCost})
}

func TestExtractRetractionZeroGhostAndLeanVerify(t *testing.T) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opF     OpID = 2
		opG     OpID = 3
	)
	a := e.InternConst(opConst, "a")
	b := e.InternConst(opConst, "b")
	z := e.InternConst(opConst, "z")
	ga := e.InternApp(opG, a)
	fga := e.InternApp(opF, ga)

	// File 1: g(a) = b (surviving). File 2: shortcut f(g(a)) = z (will be retracted!).
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {Terms: []RawID{a, b, ga, fga}, Unions: []UnionPair{{ga, b}}},
		2: {Terms: []RawID{z}, Unions: []UnionPair{{fga, z}}},
	})

	ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer ext.Close()

	edag1, err := ext.Extract(fga)
	if err != nil {
		t.Fatalf("pre-retract Extract failed: %v", err)
	}
	if edag1.TotalCost != 1 || edag1.Root().ConstKey != "z" {
		t.Fatalf("pre-retract want z (cost 1), got %s (cost %d)", edag1.Format(nil), edag1.TotalCost)
	}

	// Out-of-order retraction of File 2!
	retractedAx := formatBaseAxiomID(fga, z)
	e.Retract(2)

	edag2, pdag2, err := ext.ExplainExtraction(fga)
	if err != nil {
		t.Fatalf("post-retract ExplainExtraction failed: %v", err)
	}
	opNames := map[OpID]string{opF: "f", opG: "g"}
	if got := edag2.Format(opNames); got != "(f b)" || edag2.TotalCost != 2 {
		t.Fatalf("post-retract want (f b) cost 2, got %q cost %d", got, edag2.TotalCost)
	}
	for _, ax := range pdag2.UsedAxioms {
		if ax.AxiomID == retractedAx {
			t.Fatalf("GHOST AXIOM LEAKED: retracted %s cited in extraction proof!", retractedAx)
		}
	}
	if err := e.ValidateExtractionProof(edag2, pdag2); err != nil {
		t.Fatalf("ValidateExtractionProof post-retract failed: %v", err)
	}
	assertExtractorParity(t, "retract-zero-ghost", e, ext, ExtractorConfig{Cost: AstSizeCost})

	leanSrc, err := EmitLeanProof(pdag2, LeanEmitOptions{
		Namespace:       "DredExtractRetractTest",
		TheoremName:     "fga_eq_fb_surviving",
		RetractedAxioms: []string{retractedAx},
	})
	if err != nil {
		t.Fatalf("EmitLeanProof failed: %v", err)
	}
	if _, err := FindLeanBinary(); err == nil {
		res, err := VerifyLeanProof(leanSrc)
		if err != nil || res.HasSorryAx || !strings.Contains(res.Stdout, "does not depend on any axioms") {
			t.Fatalf("post-retract Lean verify failed: err=%v hasSorry=%v\n%s\n%s", err, res.HasSorryAx, res.Stdout, res.Stderr)
		}
		// Negative control: mutating the surviving axiom reference in the proof body to the retracted axiom MUST fail Lean!
		survAx := formatBaseAxiomID(ga, b)
		lastIdx := strings.LastIndex(leanSrc, survAx)
		if lastIdx < 0 {
			t.Fatalf("expected surviving axiom %s in emitted Lean source", survAx)
		}
		mutated := leanSrc[:lastIdx] + retractedAx + leanSrc[lastIdx+len(survAx):]
		if mutated == leanSrc {
			t.Fatalf("negative control mutation did not modify Lean source")
		}
		if _, err := VerifyLeanProof(mutated); err == nil {
			t.Fatalf("negative control unexpectedly passed Lean verification!")
		}
	}
}

// TestExtractGhostCostCycleImmunity is the CE-6 regression test:
// c1 = {a, f(c2)}, c2 = {g(c1)}. Retracting leaf `a` leaves a self-supporting cycle
// c1 <-> c2 with ZERO finite derivations. Incremental DRed-Extract must NOT retain stale
// ghost costs (1, 2) or bounce indefinitely; both classes must become ErrUnextractable.
func TestExtractGhostCostCycleImmunity(t *testing.T) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opF     OpID = 2
		opG     OpID = 3
	)
	a := e.InternConst(opConst, "a")
	b := e.InternConst(opConst, "b")
	x := e.InternConst(opConst, "x")
	y := e.InternConst(opConst, "y")
	fy := e.InternApp(opF, y)
	gx := e.InternApp(opG, x)
	// File 1 owns the cyclic backbone x = f(y), y = g(x) WITHOUT base leaves x,y?
	// Make x, y active only through File 2 (`a`), and use composite cycle {f(g_node), g(f_node)}:
	// Wait: in an e-graph, terms are finite DAGs of RawIDs, while e-classes form cycles!
	// Construct class C1 = {a, fy}, class C2 = {gx}, with fy = f(gx) and gx = g(a) -> wait:
	// To keep both fy and gx active after retracting leaf `a`, put `a` in File 2, and put
	// `p = f(q_anchor)`, `q = g(p_anchor)` where anchors live in File 1? If anchors are constants,
	// they are themselves extractable leaves! To make them unextractable leaves, forbid their op!
	// Even cleaner: use a Skolem or forbidden anchor op `opPlaceholder` (cost InfCost) so
	// p = f(q_ph) in C1, q = g(p_ph) in C2, with C1 = {p_ph, f(q_ph), a} and C2 = {q_ph, g(p_ph)}!
	const opHole OpID = 99
	h1 := e.InternConst(opHole, "h1")
	h2 := e.InternConst(opHole, "h2")
	fh2 := e.InternApp(opF, h2) // lives in C1, child h2 is in C2!
	gh1 := e.InternApp(opG, h1) // lives in C2, child h1 is in C1!

	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {
			Terms:  []RawID{h1, h2, fh2, gh1},
			Unions: []UnionPair{{h1, fh2}, {h2, gh1}},
		},
		2: {
			Terms:  []RawID{a},
			Unions: []UnionPair{{a, h1}},
		},
	})
	_ = b
	_ = fy
	_ = gx

	cfg := ExtractorConfig{
		Cost: WeightedOpCost(map[OpID]uint64{
			opHole:  InfCost, // forbids placeholder anchors, forcing cycle-only structure when `a` is gone!
			opConst: 1,
			opF:     1,
			opG:     1,
		}, 1),
	}
	ext := NewExtractor(e, cfg)
	defer ext.Close()

	// Before retraction: C1 has a (cost 1), C2 has g(h1) -> g(a) (cost 2)!
	c1, ok1, err := ext.BestCost(h1)
	if err != nil || !ok1 || c1 != 1 {
		t.Fatalf("pre-retract C1 = (%d, %v, %v), want (1, true, nil)", c1, ok1, err)
	}
	c2, ok2, err := ext.BestCost(h2)
	if err != nil || !ok2 || c2 != 2 {
		t.Fatalf("pre-retract C2 = (%d, %v, %v), want (2, true, nil)", c2, ok2, err)
	}
	assertExtractorParity(t, "cycle-pre-retract", e, ext, cfg)

	// Retract File 2 (`a`): ONLY the mutual cycle C1 = {h1, f(h2)} <-> C2 = {h2, g(h1)} remains!
	e.Retract(2)

	if _, ok, err := ext.BestCost(h1); err != nil || ok {
		t.Fatalf("GHOST COST CYCLE LEAK on C1: ok=%v err=%v", ok, err)
	}
	if _, ok, err := ext.BestCost(h2); err != nil || ok {
		t.Fatalf("GHOST COST CYCLE LEAK on C2: ok=%v err=%v", ok, err)
	}
	if _, err := ext.Extract(h1); !errors.Is(err, ErrUnextractable) {
		t.Fatalf("Extract(h1) after cycle retraction = %v, want ErrUnextractable", err)
	}
	assertExtractorParity(t, "cycle-post-retract", e, ext, cfg)

	// Recovery: File 3 adds base leaf `b` into C2! C2 becomes cost 1, C1 becomes f(b) cost 2!
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		3: {
			Terms:  []RawID{b},
			Unions: []UnionPair{{b, h2}},
		},
	})
	edag, pdag, err := ext.ExplainExtraction(fh2)
	if err != nil {
		t.Fatalf("recovery ExplainExtraction failed: %v", err)
	}
	if got := edag.Format(map[OpID]string{opF: "f", opG: "g"}); got != "(f b)" || edag.TotalCost != 2 {
		t.Fatalf("recovery extracted = %q (cost %d), want (f b) cost 2", got, edag.TotalCost)
	}
	if err := e.ValidateExtractionProof(edag, pdag); err != nil {
		t.Fatalf("recovery ValidateExtractionProof failed: %v", err)
	}
	assertExtractorParity(t, "cycle-recovery", e, ext, cfg)
}

func TestExtractUnextractableChildAndUnionRescue(t *testing.T) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opF     OpID = 2
		opHole  OpID = 99
	)
	a := e.InternConst(opConst, "a")
	b := e.InternConst(opConst, "b")
	h := e.InternConst(opHole, "hole")
	fh := e.InternApp(opF, h)

	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {Terms: []RawID{h, fh}},
	})

	cfg := ExtractorConfig{
		Cost: WeightedOpCost(map[OpID]uint64{opHole: InfCost, opConst: 1, opF: 1}, 1),
	}
	ext := NewExtractor(e, cfg)
	defer ext.Close()

	// `fh = f(hole)` is active, but its child `hole` is unextractable (InfCost) -> ErrUnextractable!
	if _, err := ext.Extract(fh); !errors.Is(err, ErrUnextractable) {
		t.Fatalf("expected ErrUnextractable for unextractable child, got %v", err)
	}
	assertExtractorParity(t, "unextractable-child", e, ext, cfg)

	// Add File 2 with `b` and union `fh = b`: now `fh` extracts as `b` with valid proof!
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		2: {Terms: []RawID{b}, Unions: []UnionPair{{fh, b}}},
	})
	edag, pdag, err := ext.ExplainExtraction(fh)
	if err != nil {
		t.Fatalf("ExplainExtraction after union with b failed: %v", err)
	}
	if edag.TotalCost != 1 || edag.Root().ConstKey != "b" {
		t.Fatalf("want b (cost 1), got %s (cost %d)", edag.Format(nil), edag.TotalCost)
	}
	if err := e.ValidateExtractionProof(edag, pdag); err != nil {
		t.Fatalf("ValidateExtractionProof failed: %v", err)
	}
	assertExtractorParity(t, "unextractable-rescued-by-union", e, ext, cfg)

	// Retract File 2 (`b`) and add File 3 (`h = a`): `fh` wakes up cleanly and extracts as `(f a)`!
	e.ApplyFileEdits([]FileID{2}, map[FileID]FileSnapshot{
		3: {Terms: []RawID{a}, Unions: []UnionPair{{h, a}}},
	})
	edag3, pdag3, err := ext.ExplainExtraction(fh)
	if err != nil || edag3.TotalCost != 2 || edag3.Format(map[OpID]string{opF: "f"}) != "(f a)" {
		t.Fatalf("re-anchored child extract = (%v, err=%v), want (f a) cost 2", edag3, err)
	}
	if err := e.ValidateExtractionProof(edag3, pdag3); err != nil {
		t.Fatalf("ValidateExtractionProof for (f a) failed: %v", err)
	}
	assertExtractorParity(t, "unextractable-child-reanchored", e, ext, cfg)
}

func TestExtractPresetsMultiExtractorAndNonSuperiorReject(t *testing.T) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opAdd   OpID = 2
		opMul   OpID = 3
		opNeg   OpID = 4
	)
	x := e.InternConst(opConst, "x")
	y := e.InternConst(opConst, "y")
	z := e.InternConst(opConst, "z")
	// Tree 1 (wide, shallow): add(mul(x, y), mul(x, z)) -> AstSize=7, AstDepth=3
	m1 := e.InternApp(opMul, x, y)
	m2 := e.InternApp(opMul, x, z)
	wide := e.InternApp(opAdd, m1, m2)
	// Tree 2 (narrow, deep): neg(neg(neg(x))) -> AstSize=4, AstDepth=4
	n1 := e.InternApp(opNeg, x)
	n2 := e.InternApp(opNeg, n1)
	deep := e.InternApp(opNeg, n2)

	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {
			Terms:  []RawID{x, y, z, m1, m2, wide, n1, n2, deep},
			Unions: []UnionPair{{wide, deep}},
		},
	})

	extSize := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	extDepth := NewExtractor(e, ExtractorConfig{Cost: AstDepthCost})
	extWeighted := NewExtractor(e, ExtractorConfig{
		Cost: WeightedOpCost(map[OpID]uint64{opNeg: InfCost, opAdd: 1, opMul: 2, opConst: 1}, 1),
	})

	// AstSize prefers narrow/deep (size 4 < 7).
	dSize, err := extSize.Extract(wide)
	if err != nil || dSize.TotalCost != 4 {
		t.Fatalf("AstSize want cost 4, got (%v, err=%v)", dSize, err)
	}
	// AstDepth prefers wide/shallow (depth 3 < 4).
	dDepth, err := extDepth.Extract(wide)
	if err != nil || dDepth.TotalCost != 3 {
		t.Fatalf("AstDepth want cost 3, got (%v, err=%v)", dDepth, err)
	}
	// WeightedOp forbids opNeg -> must pick wide (1 + (2+1+1) + (2+1+1) = 9).
	dW, err := extWeighted.Extract(deep)
	if err != nil || dW.TotalCost != 9 {
		t.Fatalf("WeightedOp want cost 9, got (%v, err=%v)", dW, err)
	}

	// Non-superior custom CostFunc (0-cost unary op) MUST fail closed with ErrNonSuperiorCost!
	badExt := NewExtractor(e, ExtractorConfig{
		Cost: func(tk TermKey, ch []uint64) uint64 {
			if tk.Arity == 0 {
				return 1
			}
			return ch[0] // violates strict superiority (cost == maxChild)!
		},
	})
	if _, err := badExt.Extract(deep); !errors.Is(err, ErrNonSuperiorCost) {
		t.Fatalf("expected ErrNonSuperiorCost, got %v", err)
	}
	badExt.Close()

	extSize.Close()
	extDepth.Close()
	extWeighted.Close()
	if _, err := extSize.Extract(wide); !errors.Is(err, ErrExtractorClosed) {
		t.Fatalf("closed extractor returned %v, want ErrExtractorClosed", err)
	}
	if len(e.extractors) != 0 {
		t.Fatalf("expected 0 attached extractors after Close(), got %d", len(e.extractors))
	}
}

func TestExtractCoalescedMultiEditAndChildClassSwap(t *testing.T) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opPair  OpID = 2
	)
	a := e.InternConst(opConst, "a")
	b := e.InternConst(opConst, "b")
	cheap := e.InternConst(opConst, "cheap")
	exp := e.InternConst(opConst, "exp")
	p := e.InternApp(opPair, a, b)

	// Asymmetric strictly-superior cost: 1 + 3*c0 + c1 (sensitive to child-slot order!).
	asymCfg := ExtractorConfig{
		Cost: func(tk TermKey, ch []uint64) uint64 {
			if tk.Arity == 0 {
				switch tk.ConstKey {
				case "cheap":
					return 1
				case "exp":
					return 10
				default:
					return 5
				}
			}
			return satAddU64(1, satAddU64(satAddU64(ch[0], satAddU64(ch[0], ch[0])), ch[1]))
		},
	}

	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {Terms: []RawID{a, b, cheap, exp, p}},
		2: {Unions: []UnionPair{{a, cheap}}},
		3: {Unions: []UnionPair{{b, exp}}},
	})

	ext := NewExtractor(e, asymCfg)
	defer ext.Close()

	// Initial: a~cheap(1), b~exp(5, since b itself costs 5 < exp 10) -> pair(a,b) = 1 + 3*1 + 5 = 9.
	if c, ok, err := ext.BestCost(p); err != nil || !ok || c != 9 {
		t.Fatalf("initial asymmetric cost = (%d,%v,%v), want 9", c, ok, err)
	}

	// Perform TWO edits BEFORE calling Sync(): swap a and b's connections!
	e.Retract(2, 3)
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		4: {Unions: []UnionPair{{b, cheap}}},
	})
	// Now a is isolated (cost 5), b~cheap (cost 1) -> pair(a,b) = 1 + 3*5 + 1 = 17!
	if c, ok, err := ext.BestCost(p); err != nil || !ok || c != 17 {
		t.Fatalf("post-swap coalesced cost = (%d,%v,%v), want 17", c, ok, err)
	}
	assertExtractorParity(t, "asymmetric-coalesced-swap", e, ext, asymCfg)
}

func TestExtractTierLLeafPeelAndBestEviction(t *testing.T) {
	e := NewEngine(Config{PromoteThreshold: 32, DemoteThreshold: 16})
	const opConst OpID = 1
	const n = 128

	// Anchor the star at terms[1]; File 1 solely owns terms[0] and attaches it to terms[1].
	terms := make([]RawID, n)
	files := make(map[FileID]FileSnapshot, n)
	for i := 0; i < n; i++ {
		terms[i] = e.InternConst(opConst, fmt.Sprintf("c%d", i))
	}
	files[1] = FileSnapshot{Terms: []RawID{terms[0]}, Unions: []UnionPair{{terms[0], terms[1]}}}
	files[2] = FileSnapshot{Terms: []RawID{terms[1]}}
	for i := 2; i < n; i++ {
		files[FileID(i+1)] = FileSnapshot{
			Terms:  []RawID{terms[i]},
			Unions: []UnionPair{{terms[1], terms[i]}},
		}
	}
	e.ApplyFileEdits(nil, files)

	// Cost = index + 1 (so terms[0] has cost 1, terms[1] has cost 2, ..., terms[127] has cost 128).
	cfg := ExtractorConfig{
		Cost: func(tk TermKey, ch []uint64) uint64 {
			if tk.Arity == 0 {
				var idx uint64
				fmt.Sscanf(tk.ConstKey, "c%d", &idx)
				return idx + 1
			}
			return AstSizeCost(tk, ch)
		},
	}
	ext := NewExtractor(e, cfg)
	defer ext.Close()

	if node, cost, ok, err := ext.BestNode(terms[0]); err != nil || !ok || node != terms[0] || cost != 1 {
		t.Fatalf("initial Tier-L best = (%d,%d,%v,%v), want (%d,1,true,nil)", node, cost, ok, err, terms[0])
	}

	// Peel non-best leaf terms[127]: large class must NOT be invalidated!
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		FileID(n): {Terms: []RawID{terms[n-1]}}, // keep term active, remove its union edge!
	})
	if err := ext.Sync(); err != nil {
		t.Fatalf("non-best peel Sync failed: %v", err)
	}
	if st := ext.Stats(); st.LastInvalidatedClasses != 1 {
		t.Fatalf("non-best Tier-L peel invalidated %d classes, want 1 (only split singleton)", st.LastInvalidatedClasses)
	}
	assertExtractorParity(t, "tierl-nonbest-peel", e, ext, cfg)

	// Now retract File 1 (evicting the ACTUAL bestNode terms[0]): large Tier-L class must cleanly fall back to terms[1] (cost 2)!
	e.Retract(1)
	if node, cost, ok, err := ext.BestNode(terms[1]); err != nil || !ok || node != terms[1] || cost != 2 {
		t.Fatalf("post-best-eviction = (%d,%d,%v,%v), want (%d,2,true,nil)", node, cost, ok, err, terms[1])
	}
	assertExtractorParity(t, "tierl-best-eviction", e, ext, cfg)
}

func TestExtractDifferentialOracleRandomized(t *testing.T) {
	rng := rand.New(rand.NewSource(20261217))
	const (
		opConst OpID = 1
		opF     OpID = 2
		opG     OpID = 3
		opAdd   OpID = 4
		opHole  OpID = 5
	)

	e := NewEngine(Config{
		PromoteThreshold:   16,
		DemoteThreshold:    8,
		CircuitBreakerFrac: 0.40,
		MaxTermDepth:       3,
	})
	// Add a congruence/symmetry-like rule: f(x) and g(x) active -> union(x, y) if f(x) == f(y) (injectivity-like)
	// plus a Skolem rule: if f(x) is active, materialize g(x).
	e.AddRule(Rule{
		Name: "skolem_g_of_f",
		Body: []BodyAtom{
			{Kind: AtomTerm, Op: opF, Arity: 1, Vars: [MaxTermArity + 1]uint8{0, 1}},
		},
		Actions: []HeadAction{
			{Kind: ActionSkolem, Op: opG, Arity: 1, Vars: [MaxTermArity + 1]uint8{2, 1}},
		},
	})

	// Build term universe: leaves (including some forbidden holes), unary f/g, binary add.
	var leaves []RawID
	for i := 0; i < 14; i++ {
		if i < 3 {
			leaves = append(leaves, e.InternConst(opHole, fmt.Sprintf("h%d", i)))
		} else {
			leaves = append(leaves, e.InternConst(opConst, fmt.Sprintf("c%d", i)))
		}
	}
	allTerms := append([]RawID(nil), leaves...)
	for i := 0; i < 24; i++ {
		switch rng.Intn(3) {
		case 0:
			c0 := allTerms[rng.Intn(len(allTerms))]
			allTerms = append(allTerms, e.InternApp(opF, c0))
		case 1:
			c0 := allTerms[rng.Intn(len(allTerms))]
			allTerms = append(allTerms, e.InternApp(opG, c0))
		default:
			c0 := allTerms[rng.Intn(len(allTerms))]
			c1 := allTerms[rng.Intn(len(allTerms))]
			allTerms = append(allTerms, e.InternApp(opAdd, c0, c1))
		}
	}

	cfgs := []ExtractorConfig{
		{Cost: AstSizeCost, CircuitBreakerFrac: 0.35},
		{Cost: AstDepthCost, CircuitBreakerFrac: 0.35},
		{
			Cost: WeightedOpCost(map[OpID]uint64{
				opHole:  InfCost,
				opConst: 2,
				opF:     3,
				opG:     1,
				opAdd:   5,
			}, 1),
			CircuitBreakerFrac: -1, // disable CB to force full incremental DRed-Extract on every step!
		},
	}
	exts := make([]*Extractor, len(cfgs))
	for i, cfg := range cfgs {
		exts[i] = NewExtractor(e, cfg)
		defer exts[i].Close()
	}

	const numFiles = 18
	hasLean := false
	if _, err := FindLeanBinary(); err == nil {
		hasLean = true
	}
	leanVerified := 0

	for step := 0; step < 300; step++ {
		// Randomly apply 1..3 coalesced edits before syncing!
		batchLen := 1
		if rng.Intn(4) == 0 {
			batchLen = 2 + rng.Intn(2)
		}
		for b := 0; b < batchLen; b++ {
			var removed []FileID
			updated := make(map[FileID]FileSnapshot)
			if rng.Intn(3) == 0 {
				removed = append(removed, FileID(1+rng.Intn(numFiles)))
			}
			if rng.Intn(4) != 0 {
				fid := FileID(1 + rng.Intn(numFiles))
				nT := 1 + rng.Intn(6)
				nU := rng.Intn(4)
				snap := FileSnapshot{
					Terms:  make([]RawID, nT),
					Unions: make([]UnionPair, nU),
				}
				for j := 0; j < nT; j++ {
					snap.Terms[j] = allTerms[rng.Intn(len(allTerms))]
				}
				for j := 0; j < nU; j++ {
					snap.Unions[j] = UnionPair{
						A: allTerms[rng.Intn(len(allTerms))],
						B: allTerms[rng.Intn(len(allTerms))],
					}
				}
				updated[fid] = snap
			}
			e.ApplyFileEdits(removed, updated)
		}

		for i, ext := range exts {
			assertExtractorParity(t, fmt.Sprintf("step-%d-ext-%d", step, i), e, ext, cfgs[i])
		}

		// Periodically validate ExplainExtraction + ValidateExtractionProof on live extractable terms!
		if step%15 == 0 {
			for _, id := range e.LiveTerms() {
				if _, ok, err := exts[0].BestCost(id); err != nil || !ok {
					continue
				}
				edag, pdag, err := exts[0].ExplainExtraction(id)
				if err != nil {
					t.Fatalf("step %d ExplainExtraction(%d) failed: %v", step, id, err)
				}
				if err := e.ValidateExtractionProof(edag, pdag); err != nil {
					t.Fatalf("step %d ValidateExtractionProof(%d) failed: %v", step, id, err)
				}
				if hasLean && leanVerified < 3 && IsSyntheticRaw(edag.Root().TermID) && len(pdag.UsedAxioms) > 0 {
					src, err := EmitLeanProof(pdag, LeanEmitOptions{
						Namespace:   fmt.Sprintf("DredExtractRand%d", leanVerified),
						TheoremName: "rand_extract_eq",
					})
					if err != nil {
						t.Fatalf("EmitLeanProof failed: %v", err)
					}
					res, err := VerifyLeanProof(src)
					if err != nil || res.HasSorryAx || !strings.Contains(res.Stdout, "does not depend on any axioms") {
						t.Fatalf("live Lean verify failed on step %d term %d: err=%v hasSorry=%v\n%s\n%s",
							step, id, err, res.HasSorryAx, res.Stdout, res.Stderr)
					}
					leanVerified++
				}
			}
		}
	}
}

func TestExtractMetamorphic10kSteps(t *testing.T) {
	rng := rand.New(rand.NewSource(987654321))
	const (
		opConst OpID = 1
		opF     OpID = 2
		opAdd   OpID = 3
		opHole  OpID = 4
	)

	e := NewEngine(Config{
		PromoteThreshold:   16,
		DemoteThreshold:    8,
		CircuitBreakerFrac: 0.35,
	})
	var terms []RawID
	for i := 0; i < 12; i++ {
		if i < 2 {
			terms = append(terms, e.InternConst(opHole, fmt.Sprintf("h%d", i)))
		} else {
			terms = append(terms, e.InternConst(opConst, fmt.Sprintf("k%d", i)))
		}
	}
	for i := 0; i < 28; i++ {
		if rng.Intn(2) == 0 {
			terms = append(terms, e.InternApp(opF, terms[rng.Intn(len(terms))]))
		} else {
			terms = append(terms, e.InternApp(opAdd, terms[rng.Intn(len(terms))], terms[rng.Intn(len(terms))]))
		}
	}

	cfg := ExtractorConfig{
		Cost: WeightedOpCost(map[OpID]uint64{
			opHole:  InfCost,
			opConst: 1,
			opF:     2,
			opAdd:   3,
		}, 1),
		CircuitBreakerFrac: -1, // exercise pure incremental DRed-Extract every step!
	}
	ext := NewExtractor(e, cfg)
	defer ext.Close()

	const numFiles = 20
	for step := 0; step < 10000; step++ {
		op := rng.Intn(10)
		switch {
		case op < 3:
			e.Retract(FileID(1 + rng.Intn(numFiles)))
		case op == 9:
			e.RebuildFromBase()
		default:
			fid := FileID(1 + rng.Intn(numFiles))
			snap := FileSnapshot{
				Terms:  make([]RawID, 1+rng.Intn(4)),
				Unions: make([]UnionPair, rng.Intn(3)),
			}
			for j := range snap.Terms {
				snap.Terms[j] = terms[rng.Intn(len(terms))]
			}
			for j := range snap.Unions {
				snap.Unions[j] = UnionPair{
					A: terms[rng.Intn(len(terms))],
					B: terms[rng.Intn(len(terms))],
				}
			}
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: snap})
		}

		if step%25 == 0 {
			if err := ext.CheckInvariants(); err != nil {
				t.Fatalf("step %d CheckInvariants failed: %v", step, err)
			}
		}
		if step%250 == 0 {
			assertExtractorParity(t, fmt.Sprintf("10k-step-%d", step), e, ext, cfg)
		}
	}
	assertExtractorParity(t, "10k-final", e, ext, cfg)
}

func FuzzIncrementalExtractor(f *testing.F) {
	f.Add([]byte{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12})
	f.Add([]byte{0, 15, 7, 3, 22, 9, 1, 18, 4, 2, 11, 0, 5, 8})
	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) < 4 {
			return
		}
		e := NewEngine(Config{PromoteThreshold: 8, DemoteThreshold: 4})
		const (
			opConst OpID = 1
			opF     OpID = 2
			opAdd   OpID = 3
		)
		terms := make([]RawID, 0, 16)
		for i := 0; i < 6; i++ {
			terms = append(terms, e.InternConst(opConst, fmt.Sprintf("c%d", i)))
		}
		for i := 0; i < 6; i++ {
			terms = append(terms, e.InternApp(opF, terms[i]))
		}
		for i := 0; i < 4; i++ {
			terms = append(terms, e.InternApp(opAdd, terms[i], terms[i+6]))
		}

		cfg := ExtractorConfig{Cost: AstSizeCost, CircuitBreakerFrac: -1}
		ext := NewExtractor(e, cfg)
		defer ext.Close()

		for i := 0; i+2 < len(data); i += 3 {
			fid := FileID(1 + (data[i] % 8))
			mode := data[i] >> 3
			t1 := terms[int(data[i+1])%len(terms)]
			t2 := terms[int(data[i+2])%len(terms)]
			switch mode % 4 {
			case 0:
				e.Retract(fid)
			case 1:
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
					fid: {Terms: []RawID{t1, t2}, Unions: []UnionPair{{t1, t2}}},
				})
			case 2:
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
					fid: {Terms: []RawID{t1}},
				})
			case 3:
				if err := ext.Sync(); err != nil {
					t.Fatalf("fuzz Sync failed: %v", err)
				}
			}
		}
		assertExtractorParity(t, "fuzz", e, ext, cfg)
		for _, id := range e.LiveTerms() {
			if _, ok, _ := ext.BestCost(id); ok {
				edag, pdag, err := ext.ExplainExtraction(id)
				if err != nil {
					t.Fatalf("fuzz ExplainExtraction(%d) failed: %v", id, err)
				}
				if err := e.ValidateExtractionProof(edag, pdag); err != nil {
					t.Fatalf("fuzz ValidateExtractionProof(%d) failed: %v", id, err)
				}
			}
		}
	})
}

// --- Benchmarks: Incremental DRed-Extract vs Full Knuth Rebuild & Proof Emission ---

func buildExtractWorkspace1500() (*Engine, []RawID, RawID, FileID) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opF     OpID = 2
		opAdd   OpID = 3
	)
	const numFiles = 1500
	files := make(map[FileID]FileSnapshot, numFiles)
	leaves := make([]RawID, numFiles)
	exprs := make([]RawID, numFiles)
	for i := 0; i < numFiles; i++ {
		c := e.InternConst(opConst, fmt.Sprintf("v%d", i))
		fc := e.InternApp(opF, c)
		leaves[i] = c
		exprs[i] = fc
		snap := FileSnapshot{Terms: []RawID{c, fc}}
		if i > 0 && i%5 == 0 {
			add := e.InternApp(opAdd, exprs[i-1], fc)
			snap.Terms = append(snap.Terms, add)
			snap.Unions = []UnionPair{{add, c}}
		}
		files[FileID(i+1)] = snap
	}
	e.ApplyFileEdits(nil, files)
	return e, leaves, exprs[numFiles-1], FileID(numFiles)
}

func BenchmarkExtractLeafEdit1500_Incremental(b *testing.B) {
	e, leaves, target, leafFID := buildExtractWorkspace1500()
	alt := e.InternConst(1, "alt_leaf")
	ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer ext.Close()
	if err := ext.Sync(); err != nil {
		b.Fatal(err)
	}

	b.ReportAllocs()
	for i := 0; b.Loop(); i++ {
		if i%2 == 0 {
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				leafFID: {Terms: []RawID{leaves[len(leaves)-1], target, alt}, Unions: []UnionPair{{target, alt}}},
			})
		} else {
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				leafFID: {Terms: []RawID{leaves[len(leaves)-1], target}},
			})
		}
		if _, err := ext.Extract(target); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkExtractLeafEdit1500_FullRebuild(b *testing.B) {
	e, leaves, target, leafFID := buildExtractWorkspace1500()
	alt := e.InternConst(1, "alt_leaf")
	ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer ext.Close()
	if err := ext.Sync(); err != nil {
		b.Fatal(err)
	}

	b.ReportAllocs()
	for i := 0; b.Loop(); i++ {
		if i%2 == 0 {
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				leafFID: {Terms: []RawID{leaves[len(leaves)-1], target, alt}, Unions: []UnionPair{{target, alt}}},
			})
		} else {
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				leafFID: {Terms: []RawID{leaves[len(leaves)-1], target}},
			})
		}
		if err := ext.Rebuild(); err != nil {
			b.Fatal(err)
		}
		if _, err := ext.Extract(target); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkExtractTierLPeel1000_Incremental(b *testing.B) {
	e := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32})
	const n = 1000
	terms := make([]RawID, n)
	files := make(map[FileID]FileSnapshot, n)
	terms[0] = e.InternConst(1, "root")
	files[1] = FileSnapshot{Terms: []RawID{terms[0]}}
	for i := 1; i < n; i++ {
		terms[i] = e.InternConst(1, fmt.Sprintf("n%d", i))
		files[FileID(i+1)] = FileSnapshot{
			Terms:  []RawID{terms[i]},
			Unions: []UnionPair{{terms[0], terms[i]}},
		}
	}
	e.ApplyFileEdits(nil, files)

	ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer ext.Close()
	if err := ext.Sync(); err != nil {
		b.Fatal(err)
	}

	peelFID := FileID(n)
	peelTerm := terms[n-1]
	b.ReportAllocs()
	for i := 0; b.Loop(); i++ {
		if i%2 == 0 {
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				peelFID: {Terms: []RawID{peelTerm}},
			})
		} else {
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				peelFID: {Terms: []RawID{peelTerm}, Unions: []UnionPair{{terms[0], peelTerm}}},
			})
		}
		if _, err := ext.Extract(peelTerm); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkExtractTierLPeel1000_FullRebuild(b *testing.B) {
	e := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32})
	const n = 1000
	terms := make([]RawID, n)
	files := make(map[FileID]FileSnapshot, n)
	terms[0] = e.InternConst(1, "root")
	files[1] = FileSnapshot{Terms: []RawID{terms[0]}}
	for i := 1; i < n; i++ {
		terms[i] = e.InternConst(1, fmt.Sprintf("n%d", i))
		files[FileID(i+1)] = FileSnapshot{
			Terms:  []RawID{terms[i]},
			Unions: []UnionPair{{terms[0], terms[i]}},
		}
	}
	e.ApplyFileEdits(nil, files)

	ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer ext.Close()
	if err := ext.Sync(); err != nil {
		b.Fatal(err)
	}

	peelFID := FileID(n)
	peelTerm := terms[n-1]
	b.ReportAllocs()
	for i := 0; b.Loop(); i++ {
		if i%2 == 0 {
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				peelFID: {Terms: []RawID{peelTerm}},
			})
		} else {
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				peelFID: {Terms: []RawID{peelTerm}, Unions: []UnionPair{{terms[0], peelTerm}}},
			})
		}
		if err := ext.Rebuild(); err != nil {
			b.Fatal(err)
		}
		if _, err := ext.Extract(peelTerm); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkExplainExtractionAndEmitLean(b *testing.B) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opF     OpID = 2
		opG     OpID = 3
		opH     OpID = 4
	)
	a := e.InternConst(opConst, "a")
	bTerm := e.InternConst(opConst, "b")
	c := e.InternConst(opConst, "c")
	d := e.InternConst(opConst, "d")
	ga := e.InternApp(opG, a)
	hb := e.InternApp(opH, bTerm)
	orig := e.InternApp(opF, ga, hb)
	shortcut := e.InternConst(opConst, "shortcut")

	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {Terms: []RawID{a, bTerm, c, d, ga, hb, orig}, Unions: []UnionPair{{ga, c}, {hb, d}}},
		2: {Terms: []RawID{shortcut}, Unions: []UnionPair{{orig, shortcut}}},
	})
	e.Retract(2)

	ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
	defer ext.Close()
	if err := ext.Sync(); err != nil {
		b.Fatal(err)
	}

	b.Run("ExplainExtraction", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if _, _, err := ext.ExplainExtraction(orig); err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("ExplainExtraction+EmitLean", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			_, pdag, err := ext.ExplainExtraction(orig)
			if err != nil {
				b.Fatal(err)
			}
			if _, err := EmitLeanProof(pdag, LeanEmitOptions{TheoremName: "bench_extract"}); err != nil {
				b.Fatal(err)
			}
		}
	})
}
