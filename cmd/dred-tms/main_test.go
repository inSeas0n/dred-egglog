package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"testing"
	"time"
)

// =============================================================================
// Completely Independent From-Scratch Ground-Truth Oracle (Zero Egglog Sharing)
// =============================================================================

type unionFind struct {
	parent map[string]string
}

func newUF() *unionFind {
	return &unionFind{parent: make(map[string]string)}
}

func (u *unionFind) add(x string) {
	if _, ok := u.parent[x]; !ok {
		u.parent[x] = x
	}
}

func (u *unionFind) find(x string) string {
	p, ok := u.parent[x]
	if !ok {
		u.parent[x] = x
		return x
	}
	if p != x {
		u.parent[x] = u.find(p)
	}
	return u.parent[x]
}

func (u *unionFind) union(a, b string) {
	ra, rb := u.find(a), u.find(b)
	if ra != rb {
		if ra < rb {
			u.parent[rb] = ra
		} else {
			u.parent[ra] = rb
		}
	}
}

// naiveTMSOracle maintains only a plain map of surviving base TypedFacts and
// recomputes Stratum-0 fixpoint + Stratum-1 stratified negation from scratch
// on every Compute() call.
type naiveTMSOracle struct {
	live map[string]TypedFact
}

func newNaiveTMSOracle() *naiveTMSOracle {
	return &naiveTMSOracle{live: make(map[string]TypedFact)}
}

func (o *naiveTMSOracle) assertFact(f TypedFact) {
	o.live[f.FactID] = f
}

func (o *naiveTMSOracle) retractFact(factID string) {
	delete(o.live, factID)
}

func (o *naiveTMSOracle) compute() TMSReport {
	tUF := newUF()
	wUF := newUF()

	activeT := make(map[string]bool)
	pubT := make(map[string]bool)
	baseSettled := make(map[string]bool)
	baseBeaten := make(map[string]bool)
	baseAdv := make(map[string]bool)
	baseWitKilled := make(map[string]bool)
	var reduces [][2]string

	for _, f := range o.live {
		switch f.Rel {
		case "active_conjecture":
			tUF.add(f.A)
			activeT[f.A] = true
		case "published_record":
			tUF.add(f.A)
			pubT[f.A] = true
		case "settled":
			tUF.add(f.A)
			baseSettled[f.A] = true
		case "record_beaten":
			tUF.add(f.A)
			baseBeaten[f.A] = true
		case "advisory_review":
			tUF.add(f.A)
			baseAdv[f.A] = true
		case "equiv_conjecture":
			tUF.add(f.A)
			tUF.add(f.B)
			tUF.union(f.A, f.B)
		case "reduces_to":
			tUF.add(f.A)
			tUF.add(f.B)
			reduces = append(reduces, [2]string{f.A, f.B})
		case "isomorphic_witness":
			wUF.add(f.A)
			wUF.add(f.B)
			wUF.union(f.A, f.B)
		case "witness_killed":
			wUF.add(f.A)
			baseWitKilled[f.A] = true
		case "target_witness":
			tUF.add(f.A)
			wUF.add(f.B)
		}
	}

	// Lift unary predicates to equivalence classes.
	activeClass := make(map[string]bool)
	for x := range activeT {
		activeClass[tUF.find(x)] = true
	}
	pubClass := make(map[string]bool)
	for x := range pubT {
		pubClass[tUF.find(x)] = true
	}
	advClass := make(map[string]bool)
	for x := range baseAdv {
		advClass[tUF.find(x)] = true
	}
	settledClass := make(map[string]bool)
	for x := range baseSettled {
		settledClass[tUF.find(x)] = true
	}
	beatenClass := make(map[string]bool)
	for x := range baseBeaten {
		beatenClass[tUF.find(x)] = true
	}
	witKilledClass := make(map[string]bool)
	for w := range baseWitKilled {
		witKilledClass[wUF.find(w)] = true
	}

	// Least fixpoint over reduces_to on target equivalence classes.
	changed := true
	for changed {
		changed = false
		for _, e := range reduces {
			ca, cb := tUF.find(e[0]), tUF.find(e[1])
			if settledClass[cb] && !settledClass[ca] {
				settledClass[ca] = true
				changed = true
			}
			if beatenClass[cb] && !beatenClass[ca] {
				beatenClass[ca] = true
				changed = true
			}
		}
	}

	// Collect all targets and equivalence classes.
	allTargets := make([]string, 0, len(tUF.parent))
	tGroups := make(map[string][]string)
	for x := range tUF.parent {
		allTargets = append(allTargets, x)
		r := tUF.find(x)
		tGroups[r] = append(tGroups[r], x)
	}
	sort.Strings(allTargets)

	equivClasses := make([][]string, 0)
	for _, m := range tGroups {
		sort.Strings(m)
		if len(m) >= 2 {
			equivClasses = append(equivClasses, m)
		}
	}
	sort.Slice(equivClasses, func(i, j int) bool { return equivClasses[i][0] < equivClasses[j][0] })

	allWits := make([]string, 0, len(wUF.parent))
	wGroups := make(map[string][]string)
	for w := range wUF.parent {
		allWits = append(allWits, w)
		r := wUF.find(w)
		wGroups[r] = append(wGroups[r], w)
	}
	sort.Strings(allWits)

	witClasses := make([][]string, 0)
	for _, m := range wGroups {
		sort.Strings(m)
		if len(m) >= 2 {
			witClasses = append(witClasses, m)
		}
	}
	sort.Slice(witClasses, func(i, j int) bool { return witClasses[i][0] < witClasses[j][0] })

	// Pass 2: Stratified negation.
	openConj := make([]string, 0)
	settledConj := make([]string, 0)
	unbeatenRec := make([]string, 0)
	beatenRec := make([]string, 0)
	advisory := make([]string, 0)
	for _, x := range allTargets {
		r := tUF.find(x)
		if settledClass[r] {
			settledConj = append(settledConj, x)
		} else if activeClass[r] {
			openConj = append(openConj, x)
		}
		if beatenClass[r] {
			beatenRec = append(beatenRec, x)
		} else if pubClass[r] {
			unbeatenRec = append(unbeatenRec, x)
		}
		if advClass[r] {
			advisory = append(advisory, x)
		}
	}

	killedWit := make([]string, 0)
	for _, w := range allWits {
		if witKilledClass[wUF.find(w)] {
			killedWit = append(killedWit, w)
		}
	}

	return TMSReport{
		OK:                 true,
		OpenConjectures:    openConj,
		SettledConjectures: settledConj,
		UnbeatenRecords:    unbeatenRec,
		BeatenRecords:      beatenRec,
		KilledWitnesses:    killedWit,
		AdvisoryReviews:    advisory,
		EquivClasses:       equivClasses,
		WitnessClasses:     witClasses,
		InvariantsOK:       true,
	}
}

func assertParity(t *testing.T, step string, got, want TMSReport) {
	t.Helper()
	if !got.InvariantsOK {
		t.Fatalf("[%s] dred-egglog CheckInvariants() failed!", step)
	}
	if !reportsEqualCore(got, want) {
		t.Fatalf("[%s] PARITY MISMATCH:\n  Open:     got=%v want=%v\n  Settled:  got=%v want=%v\n  Unbeaten: got=%v want=%v\n  Beaten:   got=%v want=%v\n  WitKill:  got=%v want=%v\n  Advisory: got=%v want=%v\n  EqClass:  got=%v want=%v\n  WitClass: got=%v want=%v",
			step,
			got.OpenConjectures, want.OpenConjectures,
			got.SettledConjectures, want.SettledConjectures,
			got.UnbeatenRecords, want.UnbeatenRecords,
			got.BeatenRecords, want.BeatenRecords,
			got.KilledWitnesses, want.KilledWitnesses,
			got.AdvisoryReviews, want.AdvisoryReviews,
			got.EquivClasses, want.EquivClasses,
			got.WitnessClasses, want.WitnessClasses,
		)
	}
}

// =============================================================================
// Ship Gate 1: Zero External Go Dependencies Boundary Gate
// =============================================================================

func TestZeroExternalGoDeps(t *testing.T) {
	goModPath := filepath.Join("..", "..", "go.mod")
	data, err := os.ReadFile(goModPath)
	if err != nil {
		t.Fatalf("read go.mod: %v", err)
	}
	for _, rawLine := range strings.Split(string(data), "\n") {
		line := strings.TrimSpace(rawLine)
		if strings.HasPrefix(line, "require") {
			t.Fatalf("Wall 1 violated: external Go dependency found in go.mod: %q", line)
		}
	}
}

// =============================================================================
// Ship Gate 2: Equational Congruence, Stratified Negation & ProofDAG Soundness
// =============================================================================

func TestEquivCongruenceStratifiedNegationAndProofDAG(t *testing.T) {
	tms := NewTMSEngine(true)
	oracle := newNaiveTMSOracle()

	initial := []TypedFact{
		{FactID: "f_act_a", Rel: "active_conjecture", A: "BORSUK-62"},
		{FactID: "f_act_b", Rel: "active_conjecture", A: "BORSUK-62-DUAL"},
		{FactID: "f_act_c", Rel: "active_conjecture", A: "MAT-02"},
		{FactID: "f_pub_r", Rel: "published_record", A: "cohn_12_1_42"},
		{FactID: "f_adv_c", Rel: "advisory_review", A: "MAT-02"},
		{FactID: "f_eq_ab", Rel: "equiv_conjecture", A: "BORSUK-62", B: "BORSUK-62-DUAL"},
		{FactID: "f_set_b", Rel: "settled", A: "BORSUK-62-DUAL"},
		{FactID: "f_wit_iso", Rel: "isomorphic_witness", A: "w_alpha", B: "w_beta"},
		{FactID: "f_wit_kill", Rel: "witness_killed", A: "w_alpha"},
	}
	if err := tms.ApplyBatch(initial); err != nil {
		t.Fatalf("ApplyBatch: %v", err)
	}
	for _, f := range initial {
		oracle.assertFact(f)
	}

	rep := tms.Evaluate([][2]string{{"BORSUK-62", "BORSUK-62-DUAL"}}, true)
	assertParity(t, "initial", rep, oracle.compute())

	// MAT-02 has an advisory review ONLY -> must stay open and NOT blocked!
	if !slices.Equal(rep.OpenConjectures, []string{"MAT-02"}) {
		t.Fatalf("expected MAT-02 open despite advisory_review, got %v", rep.OpenConjectures)
	}
	if !slices.Equal(rep.SettledConjectures, []string{"BORSUK-62", "BORSUK-62-DUAL"}) {
		t.Fatalf("expected both equivalent conjectures settled, got %v", rep.SettledConjectures)
	}
	if !slices.Equal(rep.UnbeatenRecords, []string{"cohn_12_1_42"}) {
		t.Fatalf("expected cohn_12_1_42 unbeaten, got %v", rep.UnbeatenRecords)
	}
	if !slices.Equal(rep.KilledWitnesses, []string{"w_alpha", "w_beta"}) {
		t.Fatalf("expected isomorphic witness kill propagation, got %v", rep.KilledWitnesses)
	}

	// Verify ProofDAG is valid, cycle-free, and uses congruence on status(X).
	dag, ok := rep.Explains["BORSUK-62=BORSUK-62-DUAL"]
	if !ok || !dag.Valid || len(dag.Nodes) == 0 {
		t.Fatalf("expected valid ProofDAG for BORSUK-62=BORSUK-62-DUAL, got %+v", dag)
	}
	hasCong := false
	for _, n := range dag.Nodes {
		for _, ch := range n.Children {
			if ch >= n.ID {
				t.Fatalf("ProofDAG not topologically acyclic: child %d >= node %d", ch, n.ID)
			}
		}
		if n.Kind == "congruence" {
			hasCong = true
		}
	}
	if !hasCong {
		t.Fatalf("expected congruence proof node on status(T), got nodes=%+v", dag.Nodes)
	}

	// Non-monotonic retraction: retract equiv_conjecture -> BORSUK-62 flips BACK to open!
	if !tms.RetractFact("f_eq_ab") {
		t.Fatalf("expected f_eq_ab retraction to succeed")
	}
	oracle.retractFact("f_eq_ab")
	rep2 := tms.Evaluate(nil, true)
	assertParity(t, "after_retract_equiv", rep2, oracle.compute())
	if !slices.Equal(rep2.OpenConjectures, []string{"BORSUK-62", "MAT-02"}) {
		t.Fatalf("expected BORSUK-62 to reopen after retracting equiv_conjecture, got %v", rep2.OpenConjectures)
	}

	// Assert record_beaten then retract it -> cohn_12_1_42 flips unbeaten -> beaten -> unbeaten!
	beat := TypedFact{FactID: "f_beat_r", Rel: "record_beaten", A: "cohn_12_1_42"}
	if err := tms.AssertFact(beat); err != nil {
		t.Fatalf("AssertFact beat: %v", err)
	}
	oracle.assertFact(beat)
	rep3 := tms.Evaluate(nil, false)
	assertParity(t, "after_beat", rep3, oracle.compute())
	if len(rep3.UnbeatenRecords) != 0 || !slices.Equal(rep3.BeatenRecords, []string{"cohn_12_1_42"}) {
		t.Fatalf("expected cohn_12_1_42 beaten, got unbeaten=%v beaten=%v", rep3.UnbeatenRecords, rep3.BeatenRecords)
	}

	tms.RetractFact("f_beat_r")
	oracle.retractFact("f_beat_r")
	rep4 := tms.Evaluate(nil, false)
	assertParity(t, "after_retract_beat", rep4, oracle.compute())
	if !slices.Equal(rep4.UnbeatenRecords, []string{"cohn_12_1_42"}) {
		t.Fatalf("expected cohn_12_1_42 restored to unbeaten, got %v", rep4.UnbeatenRecords)
	}
}

// =============================================================================
// Ship Gate 3: Ghost-Cycle Torture Graphs (Zero Surviving Ghost Derivations)
// =============================================================================

func TestGhostCycleTortureGraphs(t *testing.T) {
	tms := NewTMSEngine(true)
	oracle := newNaiveTMSOracle()

	// Interlocking figure-eight reduction cycle + congruence bridge:
	//   C0 -> C1 -> C2 -> C0 (3-cycle)
	//   C2 -> C3 -> C4 -> C2 (second 3-cycle sharing C2)
	//   equiv_conjecture(C4, C5)
	//   C6 -> C5 (downstream tail feeding from bridged class)
	// Root settled(C0) floods ALL 7 nodes; retracting settled(C0) must leave ZERO ghosts!
	facts := []TypedFact{
		{FactID: "a0", Rel: "active_conjecture", A: "C0"},
		{FactID: "a1", Rel: "active_conjecture", A: "C1"},
		{FactID: "a2", Rel: "active_conjecture", A: "C2"},
		{FactID: "a3", Rel: "active_conjecture", A: "C3"},
		{FactID: "a4", Rel: "active_conjecture", A: "C4"},
		{FactID: "a5", Rel: "active_conjecture", A: "C5"},
		{FactID: "a6", Rel: "active_conjecture", A: "C6"},
		{FactID: "r01", Rel: "reduces_to", A: "C0", B: "C1"},
		{FactID: "r12", Rel: "reduces_to", A: "C1", B: "C2"},
		{FactID: "r20", Rel: "reduces_to", A: "C2", B: "C0"},
		{FactID: "r23", Rel: "reduces_to", A: "C2", B: "C3"},
		{FactID: "r34", Rel: "reduces_to", A: "C3", B: "C4"},
		{FactID: "r42", Rel: "reduces_to", A: "C4", B: "C2"},
		{FactID: "eq45", Rel: "equiv_conjecture", A: "C4", B: "C5"},
		{FactID: "r65", Rel: "reduces_to", A: "C6", B: "C5"},
		{FactID: "root_set_0", Rel: "settled", A: "C0"},
	}
	if err := tms.ApplyBatch(facts); err != nil {
		t.Fatalf("ApplyBatch: %v", err)
	}
	for _, f := range facts {
		oracle.assertFact(f)
	}
	repAll := tms.Evaluate(nil, true)
	assertParity(t, "cycle_flood", repAll, oracle.compute())
	if len(repAll.SettledConjectures) != 7 || len(repAll.OpenConjectures) != 0 {
		t.Fatalf("expected all 7 cycle nodes settled, got settled=%v open=%v", repAll.SettledConjectures, repAll.OpenConjectures)
	}

	// Add a backup root at C3, then retract root_set_0 -> ALL 7 MUST STILL SURVIVE via C3!
	backup := TypedFact{FactID: "root_set_3", Rel: "settled", A: "C3"}
	if err := tms.AssertFact(backup); err != nil {
		t.Fatalf("AssertFact backup: %v", err)
	}
	oracle.assertFact(backup)
	tms.RetractFact("root_set_0")
	oracle.retractFact("root_set_0")
	repRescue := tms.Evaluate(nil, true)
	assertParity(t, "cycle_rescue", repRescue, oracle.compute())
	if len(repRescue.SettledConjectures) != 7 {
		t.Fatalf("expected backup root C3 to rescue all 7 nodes, got %v", repRescue.SettledConjectures)
	}

	// Now retract backup root C3 -> ZERO ghost derivations may survive anywhere in the figure-eight!
	tms.RetractFact("root_set_3")
	oracle.retractFact("root_set_3")
	repClean := tms.Evaluate(nil, true)
	if err := tms.engine.CheckInvariants(); err != nil {
		t.Fatalf("cycle_ghost_sweep CheckInvariants failed: %v", err)
	}
	assertParity(t, "cycle_ghost_sweep", repClean, oracle.compute())
	if len(repClean.SettledConjectures) != 0 || len(repClean.OpenConjectures) != 7 {
		t.Fatalf("GHOST CYCLE LEAK! settled=%v open=%v", repClean.SettledConjectures, repClean.OpenConjectures)
	}

	// Reassert root_set_0 again after full collapse -> must cleanly re-flood all 7!
	reassert := TypedFact{FactID: "root_set_0", Rel: "settled", A: "C0"}
	if err := tms.AssertFact(reassert); err != nil {
		t.Fatalf("reassert root_set_0: %v", err)
	}
	oracle.assertFact(reassert)
	repReassert := tms.Evaluate(nil, false)
	assertParity(t, "cycle_reassert", repReassert, oracle.compute())
	if len(repReassert.SettledConjectures) != 7 {
		t.Fatalf("expected reassert to settle all 7, got %v", repReassert.SettledConjectures)
	}
}

// =============================================================================
// Ship Gate 4: 500-Step Delete-Then-Reassert Non-Monotonic Toggle Fuzz
// =============================================================================

func TestDeleteThenReassertNonMonotonicToggleFuzz(t *testing.T) {
	rng := rand.New(rand.NewSource(20261210))
	tms := NewTMSEngine(true)
	oracle := newNaiveTMSOracle()

	const numTargets = 16
	const numWits = 8
	targets := make([]string, numTargets)
	for i := range numTargets {
		targets[i] = fmt.Sprintf("T%02d", i)
	}
	wits := make([]string, numWits)
	for i := range numWits {
		wits[i] = fmt.Sprintf("W%02d", i)
	}

	// Build a fixed universe of toggleable typed facts so delete-then-reassert
	// repeatedly exercises the exact same FileIDs and non-monotonic flips.
	var pool []TypedFact
	for i, tgt := range targets {
		pool = append(pool,
			TypedFact{FactID: fmt.Sprintf("act_%d", i), Rel: "active_conjecture", A: tgt},
			TypedFact{FactID: fmt.Sprintf("pub_%d", i), Rel: "published_record", A: tgt},
			TypedFact{FactID: fmt.Sprintf("set_%d", i), Rel: "settled", A: tgt},
			TypedFact{FactID: fmt.Sprintf("beat_%d", i), Rel: "record_beaten", A: tgt},
			TypedFact{FactID: fmt.Sprintf("adv_%d", i), Rel: "advisory_review", A: tgt},
		)
	}
	// Deterministic pool of equivalence, reduction (including cycles!), and witness edges.
	for i := range 24 {
		a := targets[rng.Intn(numTargets)]
		b := targets[rng.Intn(numTargets)]
		pool = append(pool, TypedFact{FactID: fmt.Sprintf("eq_%d", i), Rel: "equiv_conjecture", A: a, B: b})
	}
	for i := range 36 {
		a := targets[rng.Intn(numTargets)]
		b := targets[rng.Intn(numTargets)]
		pool = append(pool, TypedFact{FactID: fmt.Sprintf("red_%d", i), Rel: "reduces_to", A: a, B: b})
	}
	for i := range 12 {
		a := wits[rng.Intn(numWits)]
		b := wits[rng.Intn(numWits)]
		pool = append(pool, TypedFact{FactID: fmt.Sprintf("wiso_%d", i), Rel: "isomorphic_witness", A: a, B: b})
	}
	for i, w := range wits {
		pool = append(pool, TypedFact{FactID: fmt.Sprintf("wkill_%d", i), Rel: "witness_killed", A: w})
	}

	activeSet := make(map[string]bool)
	var activeList []string

	// Seed initial mixed active/published + edges.
	for i := range numTargets {
		f1 := pool[i*5]   // active_conjecture
		f2 := pool[i*5+1] // published_record
		for _, f := range []TypedFact{f1, f2} {
			if err := tms.AssertFact(f); err != nil {
				t.Fatalf("seed assert %s: %v", f.FactID, err)
			}
			oracle.assertFact(f)
			activeSet[f.FactID] = true
			activeList = append(activeList, f.FactID)
		}
	}

	const totalSteps = 500
	var flipsToSettled, flipsBackToOpen int
	prevOpen := make(map[string]bool)

	for step := range totalSteps {
		// Choose toggle action: 55% assert/reassert, 45% retract.
		if len(activeList) > 0 && rng.Float64() < 0.45 {
			idx := rng.Intn(len(activeList))
			fid := activeList[idx]
			activeList[idx] = activeList[len(activeList)-1]
			activeList = activeList[:len(activeList)-1]
			delete(activeSet, fid)

			tms.RetractFact(fid)
			oracle.retractFact(fid)
		} else {
			cand := pool[rng.Intn(len(pool))]
			if err := tms.AssertFact(cand); err != nil {
				t.Fatalf("step %d assert %s: %v", step, cand.FactID, err)
			}
			oracle.assertFact(cand)
			if !activeSet[cand.FactID] {
				activeSet[cand.FactID] = true
				activeList = append(activeList, cand.FactID)
			}
		}

		// Periodically also verify ProofDAG soundness and full engine invariants.
		got := tms.Evaluate(nil, step%50 == 0)
		if err := tms.engine.CheckInvariants(); err != nil {
			t.Fatalf("step %d CheckInvariants failed: %v", step, err)
		}
		want := oracle.compute()
		assertParity(t, fmt.Sprintf("fuzz_step_%d", step), got, want)

		curOpen := make(map[string]bool, len(got.OpenConjectures))
		for _, x := range got.OpenConjectures {
			curOpen[x] = true
		}
		if step > 0 {
			for x := range prevOpen {
				if !curOpen[x] {
					flipsToSettled++
				}
			}
			for x := range curOpen {
				if !prevOpen[x] {
					flipsBackToOpen++
				}
			}
		}
		prevOpen = curOpen

		if step%50 == 0 {
			for _, cls := range got.EquivClasses {
				if len(cls) >= 2 {
					dag, err := tms.ExplainTargets(cls[0], cls[len(cls)-1])
					if err != nil || dag == nil || !dag.Valid {
						t.Fatalf("step %d invalid ProofDAG for (%s, %s): err=%v dag=%+v", step, cls[0], cls[len(cls)-1], err, dag)
					}
				}
			}
		}
	}

	if flipsToSettled == 0 || flipsBackToOpen == 0 {
		t.Fatalf("expected non-monotonic flips in both directions, got toSettled=%d backToOpen=%d", flipsToSettled, flipsBackToOpen)
	}
	t.Logf("500-step toggle fuzz: 100%% parity (flipsToSettled=%d, flipsBackToOpen=%d)", flipsToSettled, flipsBackToOpen)
}

// =============================================================================
// Ship Gate 5: Performance Gate (< 10 ms on 5,000 Typed Facts)
// =============================================================================

func buildScale5000Facts() []TypedFact {
	// Build exactly 5,000 realistic typed facts across 1,500 targets:
	//   1,500 active_conjecture + 1,000 published_record + 1,000 reduces_to
	//   + 800 equiv_conjecture + 300 settled + 200 record_beaten + 200 advisory_review
	const totalFacts = 5000
	facts := make([]TypedFact, 0, totalFacts)
	for i := range 1500 {
		facts = append(facts, TypedFact{
			FactID: fmt.Sprintf("act_%d", i),
			Rel:    "active_conjecture",
			A:      fmt.Sprintf("CONJ_%04d", i),
		})
	}
	for i := range 1000 {
		facts = append(facts, TypedFact{
			FactID: fmt.Sprintf("pub_%d", i),
			Rel:    "published_record",
			A:      fmt.Sprintf("REC_%04d", i),
		})
	}
	for i := range 1000 {
		facts = append(facts, TypedFact{
			FactID: fmt.Sprintf("red_%d", i),
			Rel:    "reduces_to",
			A:      fmt.Sprintf("CONJ_%04d", i),
			B:      fmt.Sprintf("CONJ_%04d", i+1),
		})
	}
	for i := range 800 {
		facts = append(facts, TypedFact{
			FactID: fmt.Sprintf("eq_%d", i),
			Rel:    "equiv_conjecture",
			A:      fmt.Sprintf("CONJ_%04d", (i*2)%1500),
			B:      fmt.Sprintf("CONJ_%04d", (i*2+1)%1500),
		})
	}
	for i := range 300 {
		facts = append(facts, TypedFact{
			FactID: fmt.Sprintf("set_%d", i),
			Rel:    "settled",
			A:      fmt.Sprintf("CONJ_%04d", i*5),
		})
	}
	for i := range 200 {
		facts = append(facts, TypedFact{
			FactID: fmt.Sprintf("beat_%d", i),
			Rel:    "record_beaten",
			A:      fmt.Sprintf("REC_%04d", i*5),
		})
	}
	for i := range 200 {
		facts = append(facts, TypedFact{
			FactID: fmt.Sprintf("adv_%d", i),
			Rel:    "advisory_review",
			A:      fmt.Sprintf("CONJ_%04d", i*7),
		})
	}
	return facts
}

func TestScale5000TypedFactsUnder10ms(t *testing.T) {
	const totalFacts = 5000
	facts := buildScale5000Facts()
	if len(facts) != totalFacts {
		t.Fatalf("expected %d facts, built %d", totalFacts, len(facts))
	}

	// Warm Go's heap/allocator on one throwaway run so cold-process GC growth
	// does not distort the 5,000-fact engine latency measurement.
	warm := NewTMSEngine(false)
	_ = warm.ApplyBatch(facts)
	_ = warm.Evaluate(nil, false)

	t0 := time.Now()
	tms := NewTMSEngine(false)
	if err := tms.ApplyBatch(facts); err != nil {
		t.Fatalf("ApplyBatch 5000: %v", err)
	}
	tApply := time.Since(t0)
	t1 := time.Now()
	tms.RetractFact("set_0")
	tms.RetractFact("eq_0")
	tRetract := time.Since(t1)
	t2 := time.Now()
	rep := tms.Evaluate(nil, false)
	tEval := time.Since(t2)
	elapsed := time.Since(t0)

	// Verify exact parity with independent from-scratch oracle!
	oracle := newNaiveTMSOracle()
	for _, f := range facts {
		oracle.assertFact(f)
	}
	oracle.retractFact("set_0")
	oracle.retractFact("eq_0")
	assertParity(t, "scale_5000", rep, oracle.compute())

	t.Logf("5,000 typed facts + 2 retractions + 2-pass stratified eval: %.3f ms (apply=%.3fms retract=%.3fms eval=%.3fms | settled=%d open=%d unbeaten=%d beaten=%d)",
		float64(elapsed.Microseconds())/1000.0,
		float64(tApply.Microseconds())/1000.0,
		float64(tRetract.Microseconds())/1000.0,
		float64(tEval.Microseconds())/1000.0,
		len(rep.SettledConjectures), len(rep.OpenConjectures), len(rep.UnbeatenRecords), len(rep.BeatenRecords))

	limit := 10 * time.Millisecond
	if raceDetectorEnabled {
		// ThreadSanitizer (-race) adds ~5-10x memory instrumentation overhead;
		// keep the strict 10ms gate on normal builds and enforce bounded TSan latency.
		limit = 150 * time.Millisecond
	}
	if elapsed > limit {
		t.Fatalf("Wave 3.1 Ship Gate latency exceeded: 5,000 typed facts took %v (limit < %v, race=%v)", elapsed, limit, raceDetectorEnabled)
	}
}

func BenchmarkScale5000TypedFacts(b *testing.B) {
	facts := buildScale5000Facts()
	b.ReportAllocs()
	for b.Loop() {
		tms := NewTMSEngine(false)
		if err := tms.ApplyBatch(facts); err != nil {
			b.Fatalf("ApplyBatch 5000: %v", err)
		}
		tms.RetractFact("set_0")
		tms.RetractFact("eq_0")
		rep := tms.Evaluate(nil, false)
		if len(rep.SettledConjectures) != 1200 {
			b.Fatalf("unexpected settled count: %d", len(rep.SettledConjectures))
		}
	}
}

// =============================================================================
// Ship Gate 6: CLI End-to-End (Ledger JSONL + Relations + Retract + Verify-Diff)
// =============================================================================

func TestCLIEvalAndVerifyDiff(t *testing.T) {
	tmpDir := t.TempDir()
	ledgerPath := filepath.Join(tmpDir, "ledger.jsonl")
	relPath := filepath.Join(tmpDir, "relations.jsonl")

	ledgerJSONL := strings.Join([]string{
		`{"_table":"runs","run_id":"r1","target_id":"BORSUK-62","domain_family":"conjecture","verdict":"KILLED_SETTLED"}`,
		`{"_table":"runs","run_id":"r2","target_id":"BORSUK-63","domain_family":"conjecture","verdict":"LIVE"}`,
		`{"_table":"runs","run_id":"r3","target_id":"MAT-02","domain_family":"conjecture","verdict":"KILLED_MIRAGE","witness_hash":"sha_perm"}`,
		`{"_table":"runs","run_id":"r4","target_id":"cohn_12_1_42","domain_family":"grassmannian","verdict":"RECORD"}`,
		`{"_table":"events","event_id":"ev1","event_type":"RECORD_BEATEN","target_id":"cohn_12_1_42","status":"OPEN"}`,
		`{"_table":"events","event_id":"ev2","event_type":"REVIEW_INVALIDATION","target_id":"MAT-02","status":"OPEN"}`,
		`{"_table":"events","event_id":"ev3","event_type":"RECORD_BEATEN","target_id":"RESOLVED_REC","status":"RESOLVED"}`,
	}, "\n") + "\n"
	relJSONL := strings.Join([]string{
		`{"fact_id":"rel_borsuk","rel":"reduces_to","a":"BORSUK-63","b":"BORSUK-62"}`,
		`{"fact_id":"rel_wit","rel":"isomorphic_witness","a":"sha_perm","b":"sha_perm_rot"}`,
	}, "\n") + "\n"

	if err := os.WriteFile(ledgerPath, []byte(ledgerJSONL), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(relPath, []byte(relJSONL), 0o600); err != nil {
		t.Fatal(err)
	}

	var out, errBuf bytes.Buffer
	rc := runCLI([]string{"eval", "--input", ledgerPath, "--relations", relPath}, &out, &errBuf)
	if rc != 0 {
		t.Fatalf("dred-tms eval failed rc=%d stderr=%s", rc, errBuf.String())
	}
	var rep TMSReport
	if err := json.Unmarshal(out.Bytes(), &rep); err != nil {
		t.Fatalf("decode eval output: %v\nraw=%s", err, out.String())
	}
	if !rep.OK || !rep.InvariantsOK {
		t.Fatalf("expected OK report, got %+v", rep)
	}
	// BORSUK-63 reduces_to BORSUK-62 (KILLED_SETTLED) => BOTH settled!
	if !slices.Equal(rep.SettledConjectures, []string{"BORSUK-62", "BORSUK-63"}) {
		t.Fatalf("expected BORSUK-62 and BORSUK-63 settled, got %v", rep.SettledConjectures)
	}
	// MAT-02 is open despite KILLED_MIRAGE (one method killed != conjecture settled) and REVIEW_INVALIDATION (advisory)!
	if !slices.Equal(rep.OpenConjectures, []string{"MAT-02"}) {
		t.Fatalf("expected MAT-02 open, got %v", rep.OpenConjectures)
	}
	if !slices.Equal(rep.AdvisoryReviews, []string{"MAT-02"}) {
		t.Fatalf("expected MAT-02 advisory, got %v", rep.AdvisoryReviews)
	}
	if !slices.Equal(rep.BeatenRecords, []string{"cohn_12_1_42"}) {
		t.Fatalf("expected cohn_12_1_42 beaten (and RESOLVED_REC ignored), got %v", rep.BeatenRecords)
	}
	if !slices.Equal(rep.KilledWitnesses, []string{"sha_perm", "sha_perm_rot"}) {
		t.Fatalf("expected sha_perm_rot killed via isomorphic_witness, got %v", rep.KilledWitnesses)
	}

	// Verify `verify-diff` with incremental retraction of rel_borsuk passes 100%!
	out.Reset()
	errBuf.Reset()
	rc = runCLI([]string{"verify-diff", "--input", ledgerPath, "--relations", relPath, "--retract", "rel_borsuk"}, &out, &errBuf)
	if rc != 0 {
		t.Fatalf("dred-tms verify-diff failed rc=%d stdout=%s stderr=%s", rc, out.String(), errBuf.String())
	}
}
