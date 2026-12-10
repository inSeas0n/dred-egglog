package egglog

import (
	"errors"
	"fmt"
	"math/rand"
	"strings"
	"testing"
)

const opQuad OpID = 9

func requireCleanLeanProof(t *testing.T, label string, dag *ProofDAG, opts LeanEmitOptions) string {
	t.Helper()
	leanSrc, err := EmitLeanProof(dag, opts)
	if err != nil {
		t.Fatalf("[%s] EmitLeanProof failed: %v", label, err)
	}
	if strings.Contains(leanSrc, "import Mathlib") {
		t.Fatalf("[%s] emitted Lean file must be Init-only (found Mathlib import)", label)
	}
	if strings.Contains(leanSrc, "sorry") {
		t.Fatalf("[%s] emitted Lean file must contain zero sorry", label)
	}
	res, err := VerifyLeanProof(leanSrc)
	if err != nil {
		t.Fatalf("[%s] VerifyLeanProof failed: %v\n--- LEAN ---\n%s", label, err, leanSrc)
	}
	if res.ExitCode != 0 || res.HasSorryAx {
		t.Fatalf("[%s] Lean returned exit=%d hasSorryAx=%v axioms=%v", label, res.ExitCode, res.HasSorryAx, res.AxiomLines)
	}
	if len(res.AxiomLines) == 0 {
		t.Fatalf("[%s] expected #print axioms output, got none (stdout=%q stderr=%q)", label, res.Stdout, res.Stderr)
	}
	for _, line := range res.AxiomLines {
		if !strings.Contains(line, "does not depend on any axioms") {
			t.Fatalf("[%s] expected zero-axiom Init equality proof, got: %s", label, line)
		}
	}
	return leanSrc
}

func assertNoRetractedAxiomsInDAG(t *testing.T, label string, e *Engine, dag *ProofDAG, retractedAxiomIDs map[string]bool) {
	t.Helper()
	surviving := make(map[string]bool)
	for _, ax := range e.SurvivingBaseAxioms() {
		surviving[ax.AxiomID] = true
	}
	for _, ax := range dag.UsedAxioms {
		if retractedAxiomIDs[ax.AxiomID] {
			t.Fatalf("[%s] GHOST AXIOM LEAK: proof cites retracted axiom %s", label, ax.AxiomID)
		}
		if ax.Kind == "base" && !surviving[ax.AxiomID] {
			t.Fatalf("[%s] GHOST AXIOM LEAK: base axiom %s not in SurvivingBaseAxioms()", label, ax.AxiomID)
		}
	}
	for _, eid := range dag.UsedEdges {
		if !e.IsEdgeAlive(eid) {
			t.Fatalf("[%s] GHOST EDGE LEAK: proof cites dead/retracted edge %d", label, eid)
		}
	}
}

func TestExplainDAG_DiamondRetractionAndLeanMutations(t *testing.T) {
	for _, m := range standardModes() {
		t.Run(m.name, func(t *testing.T) {
			e := NewEngine(m.cfg)
			a := e.InternConst(opEntity, "a")
			b := e.InternConst(opEntity, "b")
			m1 := e.InternConst(opEntity, "m1")
			m2 := e.InternConst(opEntity, "m2")
			c := e.InternConst(opEntity, "c")
			fa := e.InternApp(opF, a)
			fb := e.InternApp(opF, b)
			pa := e.InternApp(opPair, fa, c)
			pb := e.InternApp(opPair, fb, c)

			// File 1: shortcut path a == m1 == b + composite terms
			// File 2: backup path a == m2 == b
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
				1: {
					Terms:  []RawID{pa, pb, m1},
					Unions: []UnionPair{{a, m1}, {m1, b}},
				},
				2: {
					Terms:  []RawID{pa, pb, m2},
					Unions: []UnionPair{{a, m2}, {m2, b}},
				},
			})
			if !e.Connected(pa, pb) {
				t.Fatalf("expected pair(f(a),c) == pair(f(b),c)")
			}

			// Retract File 1 out-of-order: shortcut (a=m1, m1=b) disappears; backup (a=m2, m2=b) survives!
			retracted := map[string]bool{
				formatBaseAxiomID(a, m1): true,
				formatBaseAxiomID(m1, b): true,
			}
			e.Retract(1)

			if !e.Connected(pa, pb) {
				t.Fatalf("expected backup path to keep pair(f(a),c) == pair(f(b),c) connected")
			}
			dag, err := e.ExplainDAG(pa, pb)
			if err != nil {
				t.Fatalf("ExplainDAG after retract failed: %v", err)
			}
			if err := e.ValidateProofDAG(dag); err != nil {
				t.Fatalf("ValidateProofDAG failed: %v", err)
			}
			assertNoRetractedAxiomsInDAG(t, m.name+"/after_retract_f1", e, dag, retracted)

			// Check Explain() provenance parity too
			steps, ok := e.Explain(pa, pb)
			if !ok || len(steps) == 0 {
				t.Fatalf("Explain(pa, pb) failed: ok=%v len=%d", ok, len(steps))
			}
			for _, st := range steps {
				if st.EdgeID == InvalidEdge || st.Epoch == 0 || st.Rule == "" || st.AxiomID == "" {
					t.Fatalf("missing provenance on ProofStep: %+v", st)
				}
				if retracted[st.AxiomID] {
					t.Fatalf("ProofStep leaked retracted axiom %s", st.AxiomID)
				}
			}

			// Compile emitted Lean 4 proof (only run Lean compiler once per subtest or on FullProv_TierSL + ForceTierL)
			if m.name == "FullProv_TierSL" || m.name == "FullProv_ForceTierL" {
				leanSrc := requireCleanLeanProof(t, m.name+"/diamond_surviving", dag, LeanEmitOptions{
					TheoremName:     "diamond_surviving_eq",
					RetractedAxioms: []string{formatBaseAxiomID(a, m1), formatBaseAxiomID(m1, b)},
				})

				// Verify retracted axioms never appear as hypotheses or proof expressions!
				for axID := range retracted {
					if strings.Contains(leanSrc, "("+axID+" :") {
						t.Fatalf("retracted axiom %s declared as hypothesis in Lean file", axID)
					}
				}

				// Negative Lean control 1: drop a required surviving axiom hypothesis -> MUST fail compilation!
				axDrop := formatBaseAxiomID(a, m2)
				mutatedDrop := strings.Replace(leanSrc, "("+axDrop+" :", "-- dropped (", 1)
				mutatedDrop = strings.Replace(mutatedDrop, "fun "+axDrop+" ", "fun ", 1)
				mutatedDrop = strings.Replace(mutatedDrop, " "+axDrop+" =>", " =>", 1)
				if res, err := VerifyLeanProof(mutatedDrop); err == nil || res.ExitCode == 0 {
					t.Fatalf("negative mutation (drop surviving axiom %s) unexpectedly compiled!", axDrop)
				}

				// Negative Lean control 2: cite a retracted axiom in proof body -> MUST fail compilation!
				retractedID := formatBaseAxiomID(a, m1)
				mutatedGhost := strings.Replace(leanSrc, ":= "+axDrop, ":= "+retractedID, 1)
				mutatedGhost = strings.Replace(mutatedGhost, ":= Eq.symm "+axDrop, ":= Eq.symm "+retractedID, 1)
				if mutatedGhost == leanSrc {
					t.Fatalf("failed to construct ghost-axiom mutation for %s", axDrop)
				}
				if res, err := VerifyLeanProof(mutatedGhost); err == nil || res.ExitCode == 0 {
					t.Fatalf("negative mutation (cite retracted axiom %s) unexpectedly compiled!", retractedID)
				}

				// Negative Lean control 3: corrupt conclusion to unconnected term -> MUST fail compilation!
				mutatedTarget := strings.Replace(leanSrc,
					fmt.Sprintf("    %s = %s :=", termIdent(pa), termIdent(pb)),
					fmt.Sprintf("    %s = %s :=", termIdent(pa), termIdent(c)), 1)
				if res, err := VerifyLeanProof(mutatedTarget); err == nil || res.ExitCode == 0 {
					t.Fatalf("negative mutation (corrupted target conclusion) unexpectedly compiled!")
				}
			}

			// Now retract File 2 as well (keeping pa, pb in File 3 with NO unions): MUST disconnect!
			e.ApplyFileEdits([]FileID{2}, map[FileID]FileSnapshot{
				3: {Terms: []RawID{pa, pb}},
			})
			if e.Connected(pa, pb) {
				t.Fatalf("expected pair(f(a),c) and pair(f(b),c) to be disconnected after retracting both paths")
			}
			if _, err := e.ExplainDAG(pa, pb); !errors.Is(err, ErrDisconnected) {
				t.Fatalf("expected ErrDisconnected, got %v", err)
			}
			if steps, ok := e.Explain(pa, pb); ok || len(steps) != 0 {
				t.Fatalf("expected Explain disconnected -> (nil, false), got (%v, %v)", steps, ok)
			}
		})
	}
}

func TestExplainDAG_MultiArityCongruenceAndRuleProofs_LeanVerified(t *testing.T) {
	e := NewEngine(Config{PromoteThreshold: 4, DemoteThreshold: 2, CircuitBreakerFrac: -1})
	for _, r := range standardAdversarialRules() {
		e.AddRule(r)
	}

	a := e.InternConst(opEntity, "a")
	b := e.InternConst(opEntity, "b")
	c := e.InternConst(opEntity, "c")
	d := e.InternConst(opEntity, "d")
	ia := e.InternApp(opInj, a)
	ib := e.InternApp(opInj, b)
	// Arity 1, 2, 3, and 4 composite terms + diamond reuse!
	fA := e.InternApp(opF, a)
	fB := e.InternApp(opF, b)
	pairA := e.InternApp(opPair, fA, fA)
	pairB := e.InternApp(opPair, fB, fB)
	tripA := e.InternApp(opTriple, a, c, fA)
	tripB := e.InternApp(opTriple, b, c, fB)
	quadA := e.InternApp(opQuad, a, c, d, pairA)
	quadB := e.InternApp(opQuad, b, c, d, pairB)

	// File 1 asserts base a == b (will be retracted!).
	// File 2 asserts inj(a) == inj(b), which derives a == b via injective_inj rule!
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {Terms: []RawID{quadA, quadB, tripA, tripB, ia, ib}, Unions: []UnionPair{{a, b}}},
		2: {Terms: []RawID{quadA, quadB, tripA, tripB, ia, ib}, Unions: []UnionPair{{ia, ib}}},
	})
	// Retract File 1: base a == b is gone; ONLY injective_inj from surviving inj(a) == inj(b) justifies quadA == quadB!
	e.DeleteFile(1)

	retracted := map[string]bool{formatBaseAxiomID(a, b): true}
	for _, pair := range []struct {
		name string
		u, v RawID
	}{
		{"refl", a, a},
		{"rule_inj", a, b},
		{"arity2_diamond", pairA, pairB},
		{"arity3_mixed_refl", tripA, tripB},
		{"arity4_nested_cong_rule", quadA, quadB},
		{"reversed_arity4", quadB, quadA},
	} {
		dag, err := e.ExplainDAG(pair.u, pair.v)
		if err != nil {
			t.Fatalf("[%s] ExplainDAG failed: %v", pair.name, err)
		}
		if err := e.ValidateProofDAG(dag); err != nil {
			t.Fatalf("[%s] ValidateProofDAG failed: %v", pair.name, err)
		}
		assertNoRetractedAxiomsInDAG(t, pair.name, e, dag, retracted)
		requireCleanLeanProof(t, pair.name, dag, LeanEmitOptions{
			TheoremName:     "thm_" + pair.name,
			RetractedAxioms: []string{formatBaseAxiomID(a, b)},
		})
	}

	// Verify inactive term rejection
	ghostTerm := e.InternConst(opEntity, "never_activated")
	if _, err := e.ExplainDAG(a, ghostTerm); !errors.Is(err, ErrInactiveTerm) {
		t.Fatalf("expected ErrInactiveTerm for inactive term, got %v", err)
	}
}

func TestExplainDAG_TierL_OutOfOrderDeletionsAndZeroCascadeSwap(t *testing.T) {
	// Force Tier-L LCT+ETT with > 80 vertices, cycle-max evictions, zero-cascade swaps, and out-of-order retracts.
	cfg := Config{PromoteThreshold: 16, DemoteThreshold: 8, CircuitBreakerFrac: -1}
	e := NewEngine(cfg)
	const N = 84
	nodes := make([]RawID, N)
	wraps := make([]RawID, N)
	for i := 0; i < N; i++ {
		nodes[i] = e.InternConst(opEntity, fmt.Sprintf("v%02d", i))
		wraps[i] = e.InternApp(opF, nodes[i])
	}

	// Build a ring (chain 0..N-1 + closing chord 0--N-1 + cross chords) across per-edge files.
	snaps := make(map[FileID]FileSnapshot, N+4)
	snaps[1] = FileSnapshot{Terms: append(append([]RawID(nil), nodes...), wraps...)}
	for i := 0; i < N-1; i++ {
		snaps[FileID(100+i)] = FileSnapshot{Unions: []UnionPair{{nodes[i], nodes[i+1]}}}
	}
	// Closing ring edge & backup chords so deleting one chain edge triggers a zero-cascade swap in Tier-L!
	snaps[500] = FileSnapshot{Unions: []UnionPair{{nodes[0], nodes[N-1]}}}
	snaps[501] = FileSnapshot{Unions: []UnionPair{{nodes[10], nodes[60]}}}
	e.ApplyFileEdits(nil, snaps)

	if e.Stats().TierLPromotions == 0 {
		t.Fatalf("expected Tier-L promotion for %d-vertex class", N)
	}

	// Out-of-order deletions: cut edge 20-21 and edge 50-51; ring + chord 10-60 still keep wraps[0] == wraps[N-1]!
	e.Retract(FileID(120), FileID(150))
	retracted := map[string]bool{
		formatBaseAxiomID(nodes[20], nodes[21]): true,
		formatBaseAxiomID(nodes[50], nodes[51]): true,
	}
	if !e.Connected(wraps[0], wraps[N-1]) {
		t.Fatalf("expected wraps[0] == wraps[N-1] to remain connected via backup ring/chord")
	}
	dag, err := e.ExplainDAG(wraps[0], wraps[N-1])
	if err != nil {
		t.Fatalf("Tier-L ExplainDAG failed: %v", err)
	}
	if err := e.ValidateProofDAG(dag); err != nil {
		t.Fatalf("Tier-L ValidateProofDAG failed: %v", err)
	}
	assertNoRetractedAxiomsInDAG(t, "tierL_swap", e, dag, retracted)
	requireCleanLeanProof(t, "tierL_swap", dag, LeanEmitOptions{
		TheoremName:     "tierL_zero_cascade_proof",
		RetractedAxioms: []string{formatBaseAxiomID(nodes[20], nodes[21]), formatBaseAxiomID(nodes[50], nodes[51])},
	})

	// Now cut the remaining bridges (closing edge 500 and chord 501) -> MUST disconnect wraps[0] and wraps[40]!
	e.Retract(500, 501)
	if e.Connected(wraps[0], wraps[40]) {
		t.Fatalf("expected wraps[0] and wraps[40] to disconnect after removing ring & chord")
	}
	if _, err := e.ExplainDAG(wraps[0], wraps[40]); !errors.Is(err, ErrDisconnected) {
		t.Fatalf("expected ErrDisconnected after Tier-L split, got %v", err)
	}
}

func TestExplainDAG_NegativeStructureFaultRejection(t *testing.T) {
	e := NewEngine(Config{CircuitBreakerFrac: -1})
	a := e.InternConst(opEntity, "a")
	b := e.InternConst(opEntity, "b")
	c := e.InternConst(opEntity, "c")
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {Unions: []UnionPair{{a, b}}},
		2: {Unions: []UnionPair{{b, c}}},
	})
	dag, err := e.ExplainDAG(a, c)
	if err != nil {
		t.Fatalf("ExplainDAG(a, c) failed: %v", err)
	}

	// Fault 1: non-topological self-cycle in DAG must be rejected!
	cyc := *dag
	cyc.Nodes = append([]ProofNode(nil), dag.Nodes...)
	cyc.Nodes[0].Children = []int{0}
	if err := cyc.VerifyStructure(); err == nil {
		t.Fatalf("VerifyStructure accepted cyclic node!")
	}

	// Fault 2: retract file 1 while keeping stale pre-retraction DAG -> ValidateProofDAG MUST reject ghost edge!
	e.DeleteFile(1)
	if err := e.ValidateProofDAG(dag); err == nil {
		t.Fatalf("ValidateProofDAG accepted stale DAG referencing retracted edge!")
	}
}

func TestExplainDAG_RandomizedDifferentialOracle(t *testing.T) {
	configs := []struct {
		name string
		seed int64
		cfg  Config
	}{
		{
			name: "TierS_FullProv",
			seed: 2026121001,
			cfg:  Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1},
		},
		{
			name: "ForceTierL_SingleWitnessBF",
			seed: 2026121002,
			cfg:  Config{PromoteThreshold: 5, DemoteThreshold: 2, CircuitBreakerFrac: -1, SingleWitnessBF: true},
		},
	}

	rules := []Rule{
		{
			Name: "injective_inj",
			Body: []BodyAtom{
				{Kind: AtomTerm, Op: opInj, Arity: 1, Vars: [5]uint8{0, 1}},
				{Kind: AtomTerm, Op: opInj, Arity: 1, Vars: [5]uint8{0, 2}},
			},
			Actions: []HeadAction{{Kind: ActionUnion, Vars: [5]uint8{1, 2}}},
		},
		{
			Name: "same_wire_union",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relSameWire, Arity: 2, Vars: [5]uint8{0, 1}},
			},
			Actions: []HeadAction{{Kind: ActionUnion, Vars: [5]uint8{0, 1}}},
		},
	}
	rels := []RelID{relSameWire}

	for _, tc := range configs {
		t.Run(tc.name, func(t *testing.T) {
			rng := rand.New(rand.NewSource(tc.seed))
			e := NewEngine(tc.cfg)
			for _, r := range rules {
				e.AddRule(r)
			}
			oracle := NewFullRebuildOracle(0, rules...)

			consts := make([]RawID, 8)
			for i := range consts {
				consts[i] = e.InternConst(opEntity, fmt.Sprintf("k%d", i))
			}
			pool := append([]RawID(nil), consts...)
			for i := 0; i < 5; i++ {
				pool = append(pool,
					e.InternApp(opF, consts[i]),
					e.InternApp(opInj, consts[i]),
				)
			}
			for i := 0; i < 3; i++ {
				for j := 0; j < 3; j++ {
					pool = append(pool, e.InternApp(opPair, consts[i], consts[j]))
				}
			}
			// Nested depth-2 composite terms
			pool = append(pool,
				e.InternApp(opF, e.InternApp(opF, consts[0])),
				e.InternApp(opF, e.InternApp(opF, consts[1])),
			)

			const nFiles = 14
			leanVerified := 0
			totalExplains := 0
			connectedExplains := 0

			for step := 0; step < 250; step++ {
				var removed []FileID
				updated := make(map[FileID]FileSnapshot)
				burst := 1 + rng.Intn(3)
				for b := 0; b < burst; b++ {
					fid := FileID(1 + rng.Intn(nFiles))
					if rng.Intn(100) < 40 {
						delete(updated, fid)
						removed = append(removed, fid)
						continue
					}
					var snap FileSnapshot
					for i := 0; i < 1+rng.Intn(4); i++ {
						snap.Terms = append(snap.Terms, pool[rng.Intn(len(pool))])
					}
					for i := 0; i < rng.Intn(3); i++ {
						snap.Unions = append(snap.Unions, UnionPair{pool[rng.Intn(len(pool))], pool[rng.Intn(len(pool))]})
					}
					if rng.Intn(3) == 0 {
						snap.Facts = append(snap.Facts, makeFact(relSameWire, pool[rng.Intn(len(pool))], pool[rng.Intn(len(pool))]))
					}
					updated[fid] = snap
				}

				e.ApplyFileEdits(removed, updated)
				oracle.ApplyFileEdits(removed, updated)
				AssertQuotientIsomorphic(t, fmt.Sprintf("step_%d", step), e, oracle, rels)

				// Exhaustively check Explain / ExplainDAG iff Connected across ALL live pairs every 5th step,
				// and sampled pairs every step.
				live := e.LiveTerms()
				surviving := make(map[string]bool)
				for _, ax := range e.SurvivingBaseAxioms() {
					surviving[ax.AxiomID] = true
				}
				checkPair := func(u, v RawID) {
					totalExplains++
					conn := e.Connected(u, v)
					steps, ok := e.Explain(u, v)
					dag, err := e.ExplainDAG(u, v)
					if conn {
						connectedExplains++
						if !ok {
							t.Fatalf("step %d: Connected(%d,%d)=true but Explain returned false", step, u, v)
						}
						if err != nil {
							t.Fatalf("step %d: Connected(%d,%d)=true but ExplainDAG failed: %v", step, u, v, err)
						}
						VerifyProofChain(t, e, u, v)
						if err := e.ValidateProofDAG(dag); err != nil {
							t.Fatalf("step %d: ValidateProofDAG(%d,%d) failed: %v", step, u, v, err)
						}
						for _, ax := range dag.UsedAxioms {
							if ax.Kind == "base" && !surviving[ax.AxiomID] {
								t.Fatalf("step %d: ghost base axiom %s leaked in ExplainDAG(%d,%d)", step, ax.AxiomID, u, v)
							}
						}
						// Spot-compile non-trivial multi-node proofs in real Lean 4!
						if u != v && len(dag.Nodes) >= 3 && leanVerified < 4 && (step%45 == 0) {
							requireCleanLeanProof(t, fmt.Sprintf("%s_step%d", tc.name, step), dag, LeanEmitOptions{
								TheoremName: fmt.Sprintf("fuzz_step_%d_eq", step),
							})
							leanVerified++
						}
					} else {
						if ok || len(steps) != 0 {
							t.Fatalf("step %d: Connected(%d,%d)=false but Explain returned ok=%v len=%d", step, u, v, ok, len(steps))
						}
						if !errors.Is(err, ErrDisconnected) {
							t.Fatalf("step %d: Connected(%d,%d)=false but ExplainDAG returned %v", step, u, v, err)
						}
					}
				}

				if step%5 == 0 {
					for i := 0; i < len(live); i++ {
						for j := i; j < len(live); j++ {
							checkPair(live[i], live[j])
						}
					}
				} else if len(live) >= 2 {
					for k := 0; k < 4; k++ {
						checkPair(live[rng.Intn(len(live))], live[rng.Intn(len(live))])
					}
				}
			}
			t.Logf("%s: verified %d Explain/ExplainDAG queries (%d connected, %d Lean-compiled)", tc.name, totalExplains, connectedExplains, leanVerified)
		})
	}
}

func TestExplainDAG_AdversarialGhostCyclesAndMultiFileSurvival(t *testing.T) {
	t.Run("CE1a_CongruenceInjectiveCycleZeroGhost", func(t *testing.T) {
		e := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1})
		for _, r := range standardAdversarialRules() {
			e.AddRule(r)
		}
		a := e.InternConst(opEntity, "ce1a_a")
		b := e.InternConst(opEntity, "ce1a_b")
		ia := e.InternApp(opInj, a)
		ib := e.InternApp(opInj, b)

		e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
			1: {Terms: []RawID{a, b, ia, ib}},
			2: {Unions: []UnionPair{{a, b}}},
		})
		dag, err := e.ExplainDAG(ia, ib)
		if err != nil {
			t.Fatalf("expected ia~ib before retract: %v", err)
		}
		if err := e.ValidateProofDAG(dag); err != nil {
			t.Fatalf("ValidateProofDAG failed: %v", err)
		}
		requireCleanLeanProof(t, "ce1a_before_retract", dag, LeanEmitOptions{TheoremName: "ce1a_before_eq"})

		// Retract the sole base seed; injective rule + congruence must NOT form a ghost cycle.
		e.DeleteFile(2)
		if e.Connected(a, b) || e.Connected(ia, ib) {
			t.Fatalf("CE-1a ghost survived retraction!")
		}
		if _, err := e.ExplainDAG(a, b); !errors.Is(err, ErrDisconnected) {
			t.Fatalf("expected ErrDisconnected for (a,b), got %v", err)
		}
		if _, err := e.ExplainDAG(ia, ib); !errors.Is(err, ErrDisconnected) {
			t.Fatalf("expected ErrDisconnected for (ia,ib), got %v", err)
		}
	})

	t.Run("CE1b_CyclicTermsPureCongruenceZeroGhost", func(t *testing.T) {
		e := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1})
		a := e.InternConst(opEntity, "ce1b_a")
		b := e.InternConst(opEntity, "ce1b_b")
		fa := e.InternApp(opF, a)
		fb := e.InternApp(opF, b)

		// Cyclic term equalities: a = f(a) and b = f(b), plus temporary seed a = b.
		e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
			1: {Terms: []RawID{a, b, fa, fb}, Unions: []UnionPair{{a, fa}, {b, fb}}},
			2: {Unions: []UnionPair{{a, b}}},
		})
		dag, err := e.ExplainDAG(fa, fb)
		if err != nil {
			t.Fatalf("expected fa~fb before retract: %v", err)
		}
		if err := e.ValidateProofDAG(dag); err != nil {
			t.Fatalf("ValidateProofDAG failed: %v", err)
		}
		requireCleanLeanProof(t, "ce1b_before_retract", dag, LeanEmitOptions{TheoremName: "ce1b_before_eq"})

		e.DeleteFile(2)
		if e.Connected(a, b) || e.Connected(fa, fb) {
			t.Fatalf("CE-1b cyclic-term ghost survived retraction!")
		}
		if _, err := e.ExplainDAG(fa, fb); !errors.Is(err, ErrDisconnected) {
			t.Fatalf("expected ErrDisconnected for (fa,fb), got %v", err)
		}
	})

	t.Run("MultiFileSharedBaseAxiomSurvival", func(t *testing.T) {
		e := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1})
		a := e.InternConst(opEntity, "mf_a")
		b := e.InternConst(opEntity, "mf_b")
		fa := e.InternApp(opF, a)
		fb := e.InternApp(opF, b)

		// Both File 1 and File 2 assert the same base union (a, b).
		e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
			1: {Terms: []RawID{a, b, fa, fb}, Unions: []UnionPair{{a, b}}},
			2: {Unions: []UnionPair{{a, b}}},
		})
		// Delete File 2: (a, b) MUST survive via File 1 and yield a valid Lean proof.
		e.DeleteFile(2)
		dag, err := e.ExplainDAG(fa, fb)
		if err != nil {
			t.Fatalf("expected fa~fb to survive File 2 delete: %v", err)
		}
		if err := e.ValidateProofDAG(dag); err != nil {
			t.Fatalf("ValidateProofDAG failed after File 2 delete: %v", err)
		}
		requireCleanLeanProof(t, "multifile_surviving", dag, LeanEmitOptions{TheoremName: "multifile_surviving_eq"})

		// Now delete File 1's union: both owners gone -> must disconnect cleanly.
		e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
			1: {Terms: []RawID{a, b, fa, fb}},
		})
		if _, err := e.ExplainDAG(fa, fb); !errors.Is(err, ErrDisconnected) {
			t.Fatalf("expected ErrDisconnected after all owners deleted, got %v", err)
		}
	})
}

func BenchmarkExplainDAG_And_EmitLean(b *testing.B) {
	b.Run("NestedCongruence_ExplainDAG", func(b *testing.B) {
		e := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1})
		a := e.InternConst(opEntity, "a")
		b0 := e.InternConst(opEntity, "b")
		c := e.InternConst(opEntity, "c")
		d := e.InternConst(opEntity, "d")
		fa := e.InternApp(opF, a)
		fc := e.InternApp(opF, c)
		p1 := e.InternApp(opPair, fa, d)
		p2 := e.InternApp(opPair, fc, d)
		e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
			1: {Terms: []RawID{a, b0, c, d, fa, fc, p1, p2}, Unions: []UnionPair{{a, b0}, {b0, c}}},
			2: {Unions: []UnionPair{{a, c}}},
		})
		e.DeleteFile(2) // force proof through surviving 2-hop base path + 2-level congruence
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			dag, err := e.ExplainDAG(p1, p2)
			if err != nil || len(dag.Nodes) == 0 {
				b.Fatalf("unexpected ExplainDAG failure: %v", err)
			}
		}
	})

	b.Run("NestedCongruence_ExplainAndEmitLean", func(b *testing.B) {
		e := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1})
		a := e.InternConst(opEntity, "a")
		b0 := e.InternConst(opEntity, "b")
		c := e.InternConst(opEntity, "c")
		d := e.InternConst(opEntity, "d")
		fa := e.InternApp(opF, a)
		fc := e.InternApp(opF, c)
		p1 := e.InternApp(opPair, fa, d)
		p2 := e.InternApp(opPair, fc, d)
		e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
			1: {Terms: []RawID{a, b0, c, d, fa, fc, p1, p2}, Unions: []UnionPair{{a, b0}, {b0, c}}},
			2: {Unions: []UnionPair{{a, c}}},
		})
		e.DeleteFile(2)
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			dag, err := e.ExplainDAG(p1, p2)
			if err != nil {
				b.Fatalf("ExplainDAG failed: %v", err)
			}
			src, err := EmitLeanProof(dag, LeanEmitOptions{TheoremName: "bench_eq"})
			if err != nil || len(src) == 0 {
				b.Fatalf("EmitLeanProof failed: %v", err)
			}
		}
	})

	b.Run("TierL_100Verts_PostSwap_ExplainDAG", func(b *testing.B) {
		const n = 100
		e := NewEngine(Config{PromoteThreshold: 32, DemoteThreshold: 16, CircuitBreakerFrac: -1})
		vs := make([]RawID, n)
		for i := 0; i < n; i++ {
			vs[i] = e.InternConst(opEntity, fmt.Sprintf("v%03d", i))
		}
		snaps := map[FileID]FileSnapshot{
			1: {Terms: vs},
		}
		for i := 0; i < n-1; i++ {
			snaps[FileID(i+2)] = FileSnapshot{Unions: []UnionPair{{vs[i], vs[i+1]}}}
		}
		snaps[FileID(n+5)] = FileSnapshot{Unions: []UnionPair{{vs[0], vs[n-1]}}} // backup ring closure
		e.ApplyFileEdits(nil, snaps)
		e.DeleteFile(FileID(n/2 + 2)) // cut middle bridge -> zero-cascade Tier-L swap!
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			dag, err := e.ExplainDAG(vs[10], vs[90])
			if err != nil || len(dag.Nodes) == 0 {
				b.Fatalf("Tier-L ExplainDAG failed: %v", err)
			}
		}
	})
}

func FuzzExplainDAGZeroGhost(f *testing.F) {
	f.Add([]byte{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16})
	f.Add([]byte{9, 1, 200, 42, 77, 13, 88, 255, 0, 5, 18, 99, 64, 32, 16, 8})

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) < 4 {
			return
		}
		cfg := Config{
			PromoteThreshold:   4 + int(data[0]&0x07),
			DemoteThreshold:    2 + int(data[0]&0x03),
			CircuitBreakerFrac: -1,
			SingleWitnessBF:    (data[0] & 0x08) != 0,
		}
		if cfg.DemoteThreshold >= cfg.PromoteThreshold {
			cfg.DemoteThreshold = cfg.PromoteThreshold / 2
		}
		e := NewEngine(cfg)
		consts := make([]RawID, 6)
		for i := range consts {
			consts[i] = e.InternConst(opEntity, fmt.Sprintf("z%d", i))
		}
		pool := append([]RawID(nil), consts...)
		for i := 0; i < 4; i++ {
			pool = append(pool, e.InternApp(opF, consts[i]))
		}
		for i := 0; i < 3; i++ {
			for j := 0; j < 3; j++ {
				pool = append(pool, e.InternApp(opPair, consts[i], consts[j]))
			}
		}

		pos := 1
		next := func() byte {
			if pos >= len(data) {
				return 0
			}
			b := data[pos]
			pos++
			return b
		}

		for step := 0; step < 32 && pos < len(data); step++ {
			fid := FileID(1 + next()%8)
			if next()%3 == 0 {
				e.DeleteFile(fid)
			} else {
				var snap FileSnapshot
				for i := 0; i < 1+int(next()%3); i++ {
					snap.Terms = append(snap.Terms, pool[int(next())%len(pool)])
				}
				for i := 0; i < int(next()%3); i++ {
					snap.Unions = append(snap.Unions, UnionPair{pool[int(next())%len(pool)], pool[int(next())%len(pool)]})
				}
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: snap})
			}
			live := e.LiveTerms()
			if len(live) < 2 {
				continue
			}
			u := live[int(next())%len(live)]
			v := live[int(next())%len(live)]
			conn := e.Connected(u, v)
			dag, err := e.ExplainDAG(u, v)
			if conn {
				if err != nil {
					t.Fatalf("Connected(%d,%d)=true but ExplainDAG failed: %v", u, v, err)
				}
				if err := e.ValidateProofDAG(dag); err != nil {
					t.Fatalf("ValidateProofDAG(%d,%d) failed: %v", u, v, err)
				}
				if _, err := EmitLeanProof(dag, LeanEmitOptions{}); err != nil {
					t.Fatalf("EmitLeanProof(%d,%d) failed: %v", u, v, err)
				}
			} else if !errors.Is(err, ErrDisconnected) {
				t.Fatalf("Connected(%d,%d)=false but ExplainDAG returned %v", u, v, err)
			}
		}
	})
}
