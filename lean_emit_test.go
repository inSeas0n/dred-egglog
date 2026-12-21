package egglog

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func findExplicitLean437(t *testing.T) string {
	t.Helper()
	home, err := os.UserHomeDir()
	if err != nil || home == "" {
		return ""
	}
	for _, name := range []string{"lean.exe", "lean"} {
		cand := filepath.Join(home, ".elan", "toolchains", "leanprover--lean4---v4.37.0", "bin", name)
		if info, err := os.Stat(cand); err == nil && !info.IsDir() {
			return cand
		}
	}
	return ""
}

func requireStrictPureInit437(t *testing.T, label string, leanSrc string) {
	t.Helper()
	if !strings.Contains(leanSrc, "Pure Lean 4.37.0 Init-only") {
		t.Fatalf("[%s] missing Pure Lean 4.37.0 header marker", label)
	}
	if !strings.Contains(leanSrc, "set_option autoImplicit false") {
		t.Fatalf("[%s] missing set_option autoImplicit false", label)
	}
	for _, forbidden := range []string{"import Mathlib", "sorry", "Classical.choice", "native_decide"} {
		if strings.Contains(leanSrc, forbidden) {
			t.Fatalf("[%s] emitted PureInit437 proof contains forbidden token %q:\n%s", label, forbidden, leanSrc)
		}
	}
	res, err := VerifyLeanProofStrict(leanSrc)
	if err != nil {
		t.Fatalf("[%s] VerifyLeanProofStrict failed: %v\n--- LEAN ---\n%s", label, err, leanSrc)
	}
	if res.ExitCode != 0 || res.HasSorryAx || len(res.Axioms) != 0 {
		t.Fatalf("[%s] expected 0-axiom clean elaboration, got rc=%d axioms=%v lines=%v", label, res.ExitCode, res.Axioms, res.AxiomLines)
	}
	if lean437 := findExplicitLean437(t); lean437 != "" {
		res437, err := VerifyLeanProofStrictWithBinary(lean437, leanSrc)
		if err != nil {
			t.Fatalf("[%s] explicit Lean 4.37.0 verification failed: %v\n--- LEAN ---\n%s", label, err, leanSrc)
		}
		if res437.ExitCode != 0 || len(res437.Axioms) != 0 {
			t.Fatalf("[%s] explicit Lean 4.37.0 unexpected axioms=%v lines=%v", label, res437.Axioms, res437.AxiomLines)
		}
	}
}

func TestEmitLeanProof_LegacyParityWhenPureInit437False(t *testing.T) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opF     OpID = 2
	)
	a := e.InternConst(opConst, "a")
	b := e.InternConst(opConst, "b")
	fa := e.InternApp(opF, a)
	fb := e.InternApp(opF, b)
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {Terms: []RawID{a, b, fa, fb}, Unions: []UnionPair{{a, b}}},
	})
	dag, err := e.ExplainDAG(fa, fb)
	if err != nil {
		t.Fatalf("ExplainDAG failed: %v", err)
	}
	legacy, err := EmitLeanProof(dag, LeanEmitOptions{
		Namespace:   "LegacyNS",
		TheoremName: "legacy_eq",
		PureInit437: false,
	})
	if err != nil {
		t.Fatalf("EmitLeanProof(legacy) failed: %v", err)
	}
	if !strings.Contains(legacy, "Pure Lean 4.36.0 Init-only proof certificate") {
		t.Fatalf("expected legacy Lean 4.36.0 header when PureInit437==false:\n%s", legacy)
	}
	if strings.Contains(legacy, "set_option autoImplicit false") {
		t.Fatalf("legacy output must not include PureInit437 directives:\n%s", legacy)
	}
	// Exact default zero-value parity check.
	defaultOut, err := EmitLeanProof(dag, LeanEmitOptions{
		Namespace:   "LegacyNS",
		TheoremName: "legacy_eq",
	})
	if err != nil {
		t.Fatalf("EmitLeanProof(default) failed: %v", err)
	}
	if legacy != defaultOut {
		t.Fatalf("PureInit437:false diverged from zero-value LeanEmitOptions")
	}
}

func TestEmitLeanProof_PureInit437_LiveLeanStrict(t *testing.T) {
	t.Run("IntermediateCongruenceChain_NoUnusedTypeLet", func(t *testing.T) {
		// Construct a ProofDAG where f(b) is an intermediate composite term in a transitivity
		// chain f(a) = f(b) = f(c) that does NOT appear in TargetA, TargetB, or UsedAxioms.
		// Naive emission triggers linter.unusedVariables under -DwarningAsError=true; PureInit437
		// splits typeCompTerms and bodyCompTerms so strict Lean 4.37.0 elaboration succeeds cleanly.
		const (
			opC OpID = 1
			opF OpID = 2
		)
		tA, tB, tC := RawID(0), RawID(1), RawID(2)
		tFA, tFB, tFC := RawID(3), RawID(4), RawID(5)
		dag := &ProofDAG{
			TargetA: tFA,
			TargetB: tFC,
			Epoch:   1,
			RootID:  4,
			Terms: map[RawID]TermKey{
				tA:  {Op: opC, Arity: 0, ConstKey: "a"},
				tB:  {Op: opC, Arity: 0, ConstKey: "b"},
				tC:  {Op: opC, Arity: 0, ConstKey: "c"},
				tFA: {Op: opF, Arity: 1, Children: [MaxTermArity]RawID{tA}},
				tFB: {Op: opF, Arity: 1, Children: [MaxTermArity]RawID{tB}},
				tFC: {Op: opF, Arity: 1, Children: [MaxTermArity]RawID{tC}},
			},
			UsedAxioms: []AxiomRef{
				{AxiomID: "ax_eq_0_1", Kind: "base", RuleName: "base", Epoch: 1, Rank: 0, EndpointA: tA, EndpointB: tB},
				{AxiomID: "ax_eq_1_2", Kind: "base", RuleName: "base", Epoch: 1, Rank: 0, EndpointA: tB, EndpointB: tC},
			},
			Nodes: []ProofNode{
				{ID: 0, Kind: ProofBase, Left: tA, Right: tB, Rank: 0, AxiomID: "ax_eq_0_1", EndpointA: tA, EndpointB: tB},
				{ID: 1, Kind: ProofCong, Left: tFA, Right: tFB, Rank: 1, Op: opF, Arity: 1, Children: []int{0}},
				{ID: 2, Kind: ProofBase, Left: tB, Right: tC, Rank: 0, AxiomID: "ax_eq_1_2", EndpointA: tB, EndpointB: tC},
				{ID: 3, Kind: ProofCong, Left: tFB, Right: tFC, Rank: 1, Op: opF, Arity: 1, Children: []int{2}},
				{ID: 4, Kind: ProofTrans, Left: tFA, Right: tFC, Rank: 1, Children: []int{1, 3}},
			},
		}
		leanSrc, err := EmitLeanProof(dag, LeanEmitOptions{
			Namespace:   "PureInitMidCong",
			TheoremName: "fa_eq_fc",
			PureInit437: true,
		})
		if err != nil {
			t.Fatalf("EmitLeanProof(PureInit437) failed: %v", err)
		}
		requireStrictPureInit437(t, "mid_cong", leanSrc)
	})

	t.Run("UnreachableDeadNodesAndAxiomsPruned", func(t *testing.T) {
		const opC OpID = 1
		tA, tB, tDead := RawID(0), RawID(1), RawID(2)
		dag := &ProofDAG{
			TargetA: tA,
			TargetB: tA,
			Epoch:   2,
			RootID:  1,
			Terms: map[RawID]TermKey{
				tA:    {Op: opC, Arity: 0, ConstKey: "a"},
				tB:    {Op: opC, Arity: 0, ConstKey: "b"},
				tDead: {Op: opC, Arity: 0, ConstKey: "dead"},
			},
			UsedAxioms: []AxiomRef{
				{AxiomID: "ax_eq_1_2", Kind: "base", RuleName: "base", Epoch: 1, Rank: 0, EndpointA: tB, EndpointB: tDead},
			},
			Nodes: []ProofNode{
				{ID: 0, Kind: ProofBase, Left: tB, Right: tDead, Rank: 0, AxiomID: "ax_eq_1_2", EndpointA: tB, EndpointB: tDead},
				{ID: 1, Kind: ProofRefl, Left: tA, Right: tA, Rank: 0},
			},
		}
		leanSrc, err := EmitLeanProof(dag, LeanEmitOptions{
			Namespace:   "PureInitPrune",
			TheoremName: "refl_pruned",
			PureInit437: true,
		})
		if err != nil {
			t.Fatalf("EmitLeanProof(PureInit437) failed: %v", err)
		}
		if strings.Contains(leanSrc, "ax_eq_1_2") || strings.Contains(leanSrc, "t_2") {
			t.Fatalf("dead axiom or dead term was not pruned in PureInit437 mode:\n%s", leanSrc)
		}
		requireStrictPureInit437(t, "pruned_dead_nodes", leanSrc)
	})

	t.Run("SynthesizedExtractionAndRuleProofs", func(t *testing.T) {
		e := NewEngine(Config{})
		for _, r := range standardAdversarialRules() {
			e.AddRule(r)
		}
		a := e.InternConst(opEntity, "a")
		b := e.InternConst(opEntity, "b")
		c := e.InternConst(opEntity, "c")
		ia := e.InternApp(opInj, a)
		ib := e.InternApp(opInj, b)
		fa := e.InternApp(opF, a)
		fb := e.InternApp(opF, b)
		pOrig := e.InternApp(opPair, fa, c)

		e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
			1: {Terms: []RawID{a, b, c, ia, ib, fa, fb, pOrig}, Unions: []UnionPair{{ia, ib}, {fb, c}}},
		})
		ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
		defer ext.Close()

		edag, pdag, err := ext.ExplainExtraction(pOrig)
		if err != nil {
			t.Fatalf("ExplainExtraction failed: %v", err)
		}
		if err := e.ValidateExtractionProof(edag, pdag); err != nil {
			t.Fatalf("ValidateExtractionProof failed: %v", err)
		}
		leanSrc, err := EmitLeanProof(pdag, LeanEmitOptions{
			Namespace:   "PureInitExtract.Nested",
			TheoremName: "extract_rule_cong_eq",
			PureInit437: true,
		})
		if err != nil {
			t.Fatalf("EmitLeanProof(PureInit437) failed: %v", err)
		}
		requireStrictPureInit437(t, "extract_rule_cong", leanSrc)
	})
}

func TestEmitLeanProof_PureInit437_RejectsInjectionAndReservedIdents(t *testing.T) {
	t0 := RawID(0)
	baseDAG := &ProofDAG{
		TargetA: t0,
		TargetB: t0,
		Epoch:   1,
		RootID:  0,
		Terms:   map[RawID]TermKey{t0: {Op: 1, Arity: 0, ConstKey: "a"}},
		Nodes:   []ProofNode{{ID: 0, Kind: ProofRefl, Left: t0, Right: t0}},
	}

	badCases := []struct {
		name string
		opts LeanEmitOptions
	}{
		{"namespace_newline_injection", LeanEmitOptions{Namespace: "Bad\nimport Mathlib", PureInit437: true}},
		{"namespace_keyword", LeanEmitOptions{Namespace: "sorry", PureInit437: true}},
		{"namespace_empty_segment", LeanEmitOptions{Namespace: "Good..Bad", PureInit437: true}},
		{"theorem_injection", LeanEmitOptions{TheoremName: "foo : True := by sorry", PureInit437: true}},
		{"theorem_keyword", LeanEmitOptions{TheoremName: "axiom", PureInit437: true}},
		{"theorem_leading_digit", LeanEmitOptions{TheoremName: "1bad", PureInit437: true}},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := EmitLeanProof(baseDAG, tc.opts); err == nil {
				t.Fatalf("expected EmitLeanProof to reject %s, but it succeeded", tc.name)
			}
		})
	}

	// Colliding or injected AxiomID in PureInit437 mode must also be rejected.
	t1 := RawID(1)
	badAxDAG := &ProofDAG{
		TargetA: t0,
		TargetB: t1,
		Epoch:   1,
		RootID:  0,
		Terms: map[RawID]TermKey{
			t0: {Op: 1, Arity: 0, ConstKey: "a"},
			t1: {Op: 1, Arity: 0, ConstKey: "b"},
		},
		UsedAxioms: []AxiomRef{
			{AxiomID: "t_0", Kind: "base", EndpointA: t0, EndpointB: t1},
		},
		Nodes: []ProofNode{
			{ID: 0, Kind: ProofBase, Left: t0, Right: t1, AxiomID: "t_0", EndpointA: t0, EndpointB: t1},
		},
	}
	if _, err := EmitLeanProof(badAxDAG, LeanEmitOptions{PureInit437: true}); err == nil {
		t.Fatalf("expected EmitLeanProof to reject colliding AxiomID t_0")
	}
}

func TestVerifyLeanProofStrict_RejectsDisallowedAxiomsAndSorry(t *testing.T) {
	if _, err := FindLeanBinary(); err != nil {
		t.Skip("lean binary not available")
	}

	// Positive control: theorem depending solely on propext passes <= {propext}.
	propextOnly := `
set_option autoImplicit false
theorem propext_ok : (True ∧ True) = True :=
  propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
#print axioms propext_ok
`
	res, err := VerifyLeanProofStrict(propextOnly)
	if err != nil {
		t.Fatalf("expected propext-only theorem to pass VerifyLeanProofStrict, got err=%v lines=%v", err, res.AxiomLines)
	}
	if len(res.Axioms) != 1 || res.Axioms[0] != "propext" {
		t.Fatalf("expected axioms=[propext], got %v", res.Axioms)
	}

	// Negative controls: sorry, Classical.choice, custom axiom, native_decide, Mathlib import, missing #print axioms.
	negCases := []struct {
		name string
		src  string
	}{
		{
			name: "sorry_taint",
			src:  "theorem bad_sorry : 1 = 2 := by sorry\n#print axioms bad_sorry\n",
		},
		{
			name: "classical_choice_taint",
			src:  "theorem bad_choice : ∃ n : Nat, n = 0 := by\n  have h : Nonempty Nat := ⟨0⟩\n  exact ⟨Classical.choice h, by sorry⟩\n#print axioms bad_choice\n",
		},
		{
			name: "pure_classical_choice_no_sorry",
			src:  "noncomputable def pickNat : Nat := Classical.choice ⟨0⟩\ntheorem bad_choice_clean : pickNat = pickNat := rfl\n#print axioms bad_choice_clean\n",
		},
		{
			name: "custom_axiom",
			src:  "axiom evil : 1 = 2\ntheorem bad_ax : 1 = 2 := evil\n#print axioms bad_ax\n",
		},
		{
			name: "native_decide",
			src:  "theorem bad_native : (2 + 2 == 4) = true := by native_decide\n#print axioms bad_native\n",
		},
		{
			name: "mathlib_import",
			src:  "import   Mathlib\ntheorem bad_m : True := trivial\n#print axioms bad_m\n",
		},
		{
			name: "missing_print_axioms",
			src:  "theorem no_audit : True := trivial\n",
		},
	}
	for _, tc := range negCases {
		t.Run(tc.name, func(t *testing.T) {
			if res, err := VerifyLeanProofStrict(tc.src); err == nil {
				t.Fatalf("negative control %s unexpectedly passed VerifyLeanProofStrict! axioms=%v stdout=%q", tc.name, res.Axioms, res.Stdout)
			}
		})
	}
}
