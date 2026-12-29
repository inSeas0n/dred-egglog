package egglog

import (
	"encoding/json"
	"fmt"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

type slottedEdgeJSON struct {
	EdgeID  uint32      `json:"edge_id"`
	Epoch   uint32      `json:"epoch"`
	ClassID uint32      `json:"class_id"`
	Perm    [][2]uint32 `json:"perm"`
}

type slottedOpJSON struct {
	EdgeID  uint32      `json:"edge_id"`
	ClassID uint32      `json:"class_id"`
	Perm    [][2]uint32 `json:"perm"`
}

type slottedTermJSON struct {
	Kind   string           `json:"kind"`
	S      uint32           `json:"s"`
	Tag    uint32           `json:"tag"`
	Op     uint32           `json:"op"`
	Binder uint32           `json:"binder"`
	Arg    *slottedTermJSON `json:"arg"`
	LHS    *slottedTermJSON `json:"lhs"`
	RHS    *slottedTermJSON `json:"rhs"`
	Body   *slottedTermJSON `json:"body"`
}

type slottedGoldenCaseJSON struct {
	Name                   string            `json:"name"`
	Category               string            `json:"category"`
	ExpectAccept           bool              `json:"expect_accept"`
	EvalAccept             bool              `json:"eval_accept"`
	ClassID                uint32            `json:"class_id"`
	DeleteEdgeID           uint32            `json:"delete_edge_id"`
	BaseEdges              []slottedEdgeJSON `json:"base_edges"`
	SpecOps                []slottedOpJSON   `json:"spec_ops"`
	QueryTerm              slottedTermJSON   `json:"query_term"`
	QueryPerm              [][2]uint32       `json:"query_perm"`
	RenameOld              uint32            `json:"rename_old"`
	RenameNew              uint32            `json:"rename_new"`
	DeleteMatchesRebuild   bool              `json:"delete_matches_rebuild"`
	SurvivingSymCount      int               `json:"surviving_sym_count"`
	SurvivingSyms          [][][2]uint32     `json:"surviving_syms"`
	PermActiveAfterDelete  bool              `json:"perm_active_after_delete"`
	CanonOrbitTerm         slottedTermJSON   `json:"canon_orbit_term"`
	CanonOrbitPermTerm     slottedTermJSON   `json:"canon_orbit_perm_term"`
	CanonOrbitInvariant    bool              `json:"canon_orbit_invariant"`
	EffSupportBefore       []uint32          `json:"eff_support_before"`
	EffSupportAfterRename  []uint32          `json:"eff_support_after_rename"`
	RenamedTerm            slottedTermJSON   `json:"renamed_term"`
	SafeNoCapture          bool              `json:"safe_no_capture"`
	NaiveWouldCapture      bool              `json:"naive_would_capture"`
	SpecSymCount           int               `json:"spec_sym_count"`
	RollbackSymCount       int               `json:"rollback_sym_count"`
	RollbackExact          bool              `json:"rollback_exact"`
	PermActiveInSpec       bool              `json:"perm_active_in_spec"`
	PermActiveAfterRoll    bool              `json:"perm_active_after_rollback"`
}

type slottedGoldenPayloadJSON struct {
	Schema        string                  `json:"schema"`
	SourcePaper   string                  `json:"source_paper"`
	LeanToolchain string                  `json:"lean_toolchain"`
	TotalVectors  int                     `json:"total_vectors"`
	AcceptVectors int                     `json:"accept_vectors"`
	RejectVectors int                     `json:"reject_vectors"`
	Cases         []slottedGoldenCaseJSON `json:"slotted_cases"`
}

func decodePermJSON(raw [][2]uint32) SlotPerm {
	if len(raw) == 0 {
		return nil
	}
	out := make(SlotPerm, len(raw))
	for i, kv := range raw {
		out[i] = SlotPair{Src: kv[0], Dst: kv[1]}
	}
	return out
}

func decodeTermJSON(j slottedTermJSON) SlottedTerm {
	switch j.Kind {
	case "slot":
		return MkSlot(j.S)
	case "const":
		return MkConst(j.Tag)
	case "unary":
		return MkUnary(j.Op, decodeTermJSON(*j.Arg))
	case "app":
		return MkApp(j.Op, decodeTermJSON(*j.LHS), decodeTermJSON(*j.RHS))
	case "bind":
		return MkBind(j.Binder, decodeTermJSON(*j.Body))
	default:
		panic(fmt.Sprintf("unknown term kind %q", j.Kind))
	}
}

func permsListEqual(a, b []SlotPerm) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !EqualPerm(a[i], b[i]) {
			return false
		}
	}
	return true
}

func validateSlottedGoldenFile(path string) (int, int, int, float64, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: read %s: %w", path, err)
	}
	var payload slottedGoldenPayloadJSON
	if err := json.Unmarshal(raw, &payload); err != nil {
		return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: unmarshal %s: %w", path, err)
	}
	if payload.Schema != "dred-egglog-slotted-golden-vectors-v1" {
		return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: unexpected schema %q", payload.Schema)
	}
	if payload.LeanToolchain != "leanprover/lean4:v4.37.0" {
		return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: unexpected toolchain %q", payload.LeanToolchain)
	}
	if len(payload.Cases) != 64 || payload.TotalVectors != 64 || payload.AcceptVectors != 32 || payload.RejectVectors != 32 {
		return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: expected 64 (32+32) vectors, got len=%d total=%d acc=%d rej=%d",
			len(payload.Cases), payload.TotalVectors, payload.AcceptVectors, payload.RejectVectors)
	}

	var leanObs, goObs []float64
	rec := func(l, g int) {
		leanObs = append(leanObs, float64(l))
		goObs = append(goObs, float64(g))
	}
	b2i := func(b bool) int {
		if b {
			return 1
		}
		return 0
	}

	accCount := 0
	rejCount := 0
	for _, tc := range payload.Cases {
		if tc.ExpectAccept {
			accCount++
		} else {
			rejCount++
		}
		if tc.ExpectAccept != tc.EvalAccept {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: lean expect_accept=%v != eval_accept=%v",
				tc.Name, tc.ExpectAccept, tc.EvalAccept)
		}

		// Build base graph.
		g0 := NewSlottedEGraph()
		for _, e := range tc.BaseEdges {
			g0.AddBaseEdge(e.EdgeID, e.ClassID, decodePermJSON(e.Perm))
		}

		// 1. Test incremental DRed deletion vs full rebuild oracle.
		gDel := g0.Clone()
		gDel.DeleteSlotEdge(tc.DeleteEdgeID)
		gReb := gDel.RebuildSlottedFromBase()
		if !EqualSymTables(gDel, gReb) {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M01 [%s]: incremental DeleteSlotEdge diverged from RebuildSlottedFromBase", tc.Name)
		}
		gotSyms := gDel.ActiveSymmetries(tc.ClassID)
		wantSyms := make([]SlotPerm, len(tc.SurvivingSyms))
		for i, sp := range tc.SurvivingSyms {
			wantSyms[i] = decodePermJSON(sp)
		}
		if len(gotSyms) != tc.SurvivingSymCount || !permsListEqual(gotSyms, wantSyms) {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M01 [%s]: surviving_syms lean=%d go=%d",
				tc.Name, tc.SurvivingSymCount, len(gotSyms))
		}
		qPerm := decodePermJSON(tc.QueryPerm)
		gotActiveAfterDel := gDel.HasActiveSymmetry(tc.ClassID, qPerm)
		if gotActiveAfterDel != tc.PermActiveAfterDelete {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M01 [%s]: perm_active_after_delete lean=%v go=%v",
				tc.Name, tc.PermActiveAfterDelete, gotActiveAfterDel)
		}

		// 2. Test canonical least-orbit representative & canonical orbit hash invariance.
		qTerm := decodeTermJSON(tc.QueryTerm)
		pTerm := ApplyPermToTerm(qPerm, qTerm)
		gotOrbitT := gDel.CanonOrbit(tc.ClassID, qTerm)
		gotOrbitPT := gDel.CanonOrbit(tc.ClassID, pTerm)
		wantOrbitT := decodeTermJSON(tc.CanonOrbitTerm)
		wantOrbitPT := decodeTermJSON(tc.CanonOrbitPermTerm)
		if !EqualTerm(gotOrbitT, wantOrbitT) || !EqualTerm(gotOrbitPT, wantOrbitPT) {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M02 [%s]: canonOrbit term mismatch", tc.Name)
		}
		gotOrbitInv := EqualTerm(gotOrbitPT, gotOrbitT)
		if gotOrbitInv != tc.CanonOrbitInvariant {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M02 [%s]: canon_orbit_invariant lean=%v go=%v",
				tc.Name, tc.CanonOrbitInvariant, gotOrbitInv)
		}
		hT := gDel.CanonOrbitHash(tc.ClassID, qTerm)
		hPT := gDel.CanonOrbitHash(tc.ClassID, pTerm)
		if gotOrbitInv && hT != hPT {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M02 [%s]: CanonOrbitHash not invariant under active symmetry (%x != %x)",
				tc.Name, hT, hPT)
		}

		// 3. Test capture-avoiding alpha-renaming and effective support preservation.
		gotSuppBefore := EffSupport(qTerm)
		wantSuppBefore := tc.EffSupportBefore
		if wantSuppBefore == nil {
			wantSuppBefore = []uint32{}
		}
		if !slices.Equal(gotSuppBefore, wantSuppBefore) {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M03 [%s]: eff_support_before lean=%v go=%v",
				tc.Name, wantSuppBefore, gotSuppBefore)
		}
		gotRenamed := RenameSlot(qTerm, tc.RenameOld, tc.RenameNew)
		gotSuppAfter := EffSupport(gotRenamed)
		wantSuppAfter := tc.EffSupportAfterRename
		if wantSuppAfter == nil {
			wantSuppAfter = []uint32{}
		}
		expectedReplaced := ReplaceSlot(gotSuppBefore, tc.RenameOld, tc.RenameNew)
		if !slices.Equal(gotSuppAfter, expectedReplaced) || !slices.Equal(gotSuppAfter, wantSuppAfter) {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M03 [%s]: eff_support_after_rename capture violation lean=%v expected=%v go=%v",
				tc.Name, wantSuppAfter, expectedReplaced, gotSuppAfter)
		}
		wantRenamed := decodeTermJSON(tc.RenamedTerm)
		if !EqualTerm(gotRenamed, wantRenamed) {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M03 [%s]: renamed_term mismatch", tc.Name)
		}

		// 4. Test speculative epoch insertion & exact DRed rollback.
		gSpec := g0.Clone()
		ops := make([]SlotOp, len(tc.SpecOps))
		for i, op := range tc.SpecOps {
			ops[i] = SlotOp{EdgeID: op.EdgeID, ClassID: op.ClassID, Perm: decodePermJSON(op.Perm)}
		}
		gSpec.BeginSpeculative(ops)
		gotSpecCount := len(gSpec.ActiveSymmetries(tc.ClassID))
		gotActiveInSpec := gSpec.HasActiveSymmetry(tc.ClassID, qPerm)
		if gotSpecCount != tc.SpecSymCount || gotActiveInSpec != tc.PermActiveInSpec {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M04 [%s]: spec state mismatch count=%d/%d active=%v/%v",
				tc.Name, gotSpecCount, tc.SpecSymCount, gotActiveInSpec, tc.PermActiveInSpec)
		}
		gSpec.RollbackSpeculative()
		gotRollCount := len(gSpec.ActiveSymmetries(tc.ClassID))
		gotActiveAfterRoll := gSpec.HasActiveSymmetry(tc.ClassID, qPerm)
		if !EqualSymTables(gSpec, g0) || gotRollCount != tc.RollbackSymCount || gotActiveAfterRoll != tc.PermActiveAfterRoll {
			return 0, 0, 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH WITNESS_SLOTTED_M04 [%s]: rollback ghost symmetry detected count=%d/%d active=%v/%v",
				tc.Name, gotRollCount, tc.RollbackSymCount, gotActiveAfterRoll, tc.PermActiveAfterRoll)
		}

		rec(tc.SurvivingSymCount, len(gotSyms))
		rec(b2i(tc.PermActiveAfterDelete), b2i(gotActiveAfterDel))
		rec(b2i(tc.CanonOrbitInvariant), b2i(gotOrbitInv))
		rec(len(wantSuppAfter), len(gotSuppAfter))
		rec(tc.SpecSymCount, gotSpecCount)
		rec(tc.RollbackSymCount, gotRollCount)
		rec(b2i(tc.PermActiveAfterRoll), b2i(gotActiveAfterRoll))
	}

	if accCount != 32 || rejCount != 32 {
		return 0, accCount, rejCount, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: unbalanced accept=%d reject=%d", accCount, rejCount)
	}
	r := pearsonCorrelation(leanObs, goObs)
	if math.IsNaN(r) || r < 0.999999 {
		return 0, accCount, rejCount, r, fmt.Errorf("FAIL_PARITY_MISMATCH: Pearson r=%.6f < 0.999999", r)
	}
	return len(payload.Cases), accCount, rejCount, r, nil
}

func TestSlottedDRedGoldenVectorsParity64(t *testing.T) {
	path := os.Getenv("SLOTTED_GOLDEN_PATH")
	if path == "" {
		path = filepath.Join("artifacts", "slotted_golden_vectors.json")
	}
	n, acc, rej, r, err := validateSlottedGoldenFile(path)
	if err != nil {
		t.Fatalf("%v", err)
	}
	t.Logf("Slotted DRed Lean<->Go golden parity verified: checked=%d (accept=%d reject=%d) agreement_rate=1.000000 Pearson r=%.6f",
		n, acc, rej, r)
}

func TestSlottedDRedMutantWitnessesDirect(t *testing.T) {
	// Witness M01: Stale symmetry must vanish after deleting edge 11 from S_3 class.
	g := NewSlottedEGraph()
	p01 := SlotPerm{{0, 1}, {1, 0}}
	p12 := SlotPerm{{1, 2}, {2, 1}}
	p012 := SlotPerm{{0, 1}, {1, 2}, {2, 0}}
	g.AddBaseEdge(10, 1, p01)
	g.AddBaseEdge(11, 1, p12)
	g.AddBaseEdge(20, 2, p01)
	g.DeleteSlotEdge(11)
	reb := g.RebuildSlottedFromBase()
	if !EqualSymTables(g, reb) || g.HasActiveSymmetry(1, p012) {
		t.Fatalf("WITNESS_SLOTTED_M01: stale 3-cycle symmetry survived DeleteSlotEdge(11)")
	}

	// Witness M02: CanonOrbitHash must equate orbit-equivalent terms under active swap (0 <-> 1).
	t1 := MkApp(5, MkSlot(1), MkSlot(0))
	t2 := ApplyPermToTerm(p01, t1)
	if g.CanonOrbitHash(2, t1) != g.CanonOrbitHash(2, t2) {
		t.Fatalf("WITNESS_SLOTTED_M02: CanonOrbitHash diverged on orbit-equivalent terms")
	}

	// Witness M03: RenameSlot must avoid alpha-capture when binder == sNew.
	capTerm := MkBind(1, MkApp(7, MkSlot(0), MkSlot(1)))
	renamed := RenameSlot(capTerm, 0, 1)
	wantSupp := ReplaceSlot(EffSupport(capTerm), 0, 1)
	if !slices.Equal(EffSupport(renamed), wantSupp) {
		t.Fatalf("WITNESS_SLOTTED_M03: alpha-capture collapsed effSupport=%v (want %v)", EffSupport(renamed), wantSupp)
	}

	// Witness M04: Speculative symmetry must not survive RollbackSpeculative.
	gSpec := g.Clone()
	gSpec.BeginSpeculative([]SlotOp{
		{EdgeID: 30, ClassID: 3, Perm: p01},
		{EdgeID: 31, ClassID: 2, Perm: p012},
	})
	if !gSpec.HasActiveSymmetry(2, p012) || !gSpec.HasActiveSymmetry(3, p01) {
		t.Fatalf("expected speculative symmetries active before rollback")
	}
	gSpec.RollbackSpeculative()
	if !EqualSymTables(gSpec, g) || gSpec.HasActiveSymmetry(2, p012) || gSpec.HasActiveSymmetry(3, p01) {
		t.Fatalf("WITNESS_SLOTTED_M04: ghost speculative symmetry survived RollbackSpeculative")
	}

	// Regression guard: speculative rollback sharing a base EdgeID preserves reverse index for surviving base edge.
	gShared := NewSlottedEGraph()
	gShared.AddBaseEdge(10, 1, p01)
	gShared.BeginSpeculative([]SlotOp{{EdgeID: 10, ClassID: 1, Perm: p12}})
	gShared.RollbackSpeculative()
	if !gShared.HasActiveSymmetry(1, p01) || gShared.HasActiveSymmetry(1, p12) {
		t.Fatalf("shared EdgeID rollback corrupted base symmetry")
	}
	if updated := gShared.DeleteSlotEdge(10); updated != 1 || gShared.HasActiveSymmetry(1, p01) {
		t.Fatalf("shared EdgeID rollback dropped reverse edgeToClasses index for surviving base edge (updated=%d)", updated)
	}
}

func TestSlottedDRedTamperedGoldenJSONFailClosed(t *testing.T) {
	origPath := filepath.Join("artifacts", "slotted_golden_vectors.json")
	raw, err := os.ReadFile(origPath)
	if err != nil {
		t.Fatalf("read golden file: %v", err)
	}
	var payload slottedGoldenPayloadJSON
	if err := json.Unmarshal(raw, &payload); err != nil {
		t.Fatalf("unmarshal golden file: %v", err)
	}
	payload.Cases[0].SurvivingSymCount += 7
	tamperedBytes, err := json.MarshalIndent(payload, "", "  ")
	if err != nil {
		t.Fatalf("marshal tampered json: %v", err)
	}
	tmpFile := filepath.Join(t.TempDir(), "tampered_slotted_golden.json")
	if err := os.WriteFile(tmpFile, tamperedBytes, 0o600); err != nil {
		t.Fatalf("write tampered json: %v", err)
	}
	if _, _, _, _, err := validateSlottedGoldenFile(tmpFile); err == nil {
		t.Fatalf("tampered slotted golden JSON unexpectedly passed parity validator!")
	}
}

func TestSlottedDRedRandomizedDifferentialOracle1000(t *testing.T) {
	rng := rand.New(rand.NewSource(20261229))
	permPool := []SlotPerm{
		{{0, 1}, {1, 0}},
		{{1, 2}, {2, 1}},
		{{0, 2}, {2, 0}},
		{{2, 3}, {3, 2}},
		{{0, 1}, {1, 2}, {2, 0}},
		{{0, 2}, {2, 1}, {1, 0}},
		{{0, 1}, {1, 2}, {2, 3}, {3, 0}},
		{{0, 1}, {1, 0}, {2, 3}, {3, 2}},
	}

	for trial := 0; trial < 1000; trial++ {
		g := NewSlottedEGraph()
		var edgeIDs []uint32
		nextEID := uint32(1)
		nClasses := uint32(2 + rng.Intn(6))
		nInit := 4 + rng.Intn(10)
		for i := 0; i < nInit; i++ {
			cid := uint32(1 + rng.Intn(int(nClasses)))
			p := permPool[rng.Intn(len(permPool))]
			g.AddBaseEdge(nextEID, cid, p)
			edgeIDs = append(edgeIDs, nextEID)
			nextEID++
		}
		if !EqualSymTables(g, g.RebuildSlottedFromBase()) {
			t.Fatalf("trial %d init mismatch vs rebuild", trial)
		}

		// Interleave speculative begin/rollback/commit and incremental deletes.
		steps := 3 + rng.Intn(5)
		for step := 0; step < steps; step++ {
			switch rng.Intn(3) {
			case 0: // Incremental delete
				if len(edgeIDs) > 0 {
					idx := rng.Intn(len(edgeIDs))
					eid := edgeIDs[idx]
					edgeIDs = append(edgeIDs[:idx], edgeIDs[idx+1:]...)
					g.DeleteSlotEdge(eid)
					if !EqualSymTables(g, g.RebuildSlottedFromBase()) {
						t.Fatalf("trial %d step %d DeleteSlotEdge(%d) diverged from RebuildSlottedFromBase", trial, step, eid)
					}
				}
			case 1: // Speculative push + exact rollback
				snap := g.Clone()
				var ops []SlotOp
				nOps := 1 + rng.Intn(4)
				for k := 0; k < nOps; k++ {
					ops = append(ops, SlotOp{
						EdgeID:  nextEID,
						ClassID: uint32(1 + rng.Intn(int(nClasses)+2)),
						Perm:    permPool[rng.Intn(len(permPool))],
					})
					nextEID++
				}
				g.BeginSpeculative(ops)
				if !EqualSymTables(g, g.RebuildSlottedFromBase()) {
					t.Fatalf("trial %d step %d BeginSpeculative diverged from RebuildSlottedFromBase", trial, step)
				}
				g.RollbackSpeculative()
				if !EqualSymTables(g, snap) {
					t.Fatalf("trial %d step %d RollbackSpeculative failed exact restoration", trial, step)
				}
			case 2: // Verify orbit invariance + capture-avoiding alpha rename on random class
				cid := uint32(1 + rng.Intn(int(nClasses)))
				syms := g.ActiveSymmetries(cid)
				pi := syms[rng.Intn(len(syms))]
				term := MkBind(uint32(rng.Intn(4)), MkApp(uint32(rng.Intn(5)), MkSlot(uint32(rng.Intn(4))), MkSlot(uint32(rng.Intn(4)))))
				if !EqualTerm(g.CanonOrbit(cid, ApplyPermToTerm(pi, term)), g.CanonOrbit(cid, term)) {
					t.Fatalf("trial %d step %d CanonOrbit not invariant under active symmetry %v", trial, step, pi)
				}
				if g.CanonOrbitHash(cid, ApplyPermToTerm(pi, term)) != g.CanonOrbitHash(cid, term) {
					t.Fatalf("trial %d step %d CanonOrbitHash not invariant under active symmetry %v", trial, step, pi)
				}
				sOld := uint32(rng.Intn(4))
				sNew := uint32(rng.Intn(4))
				renamed := RenameSlot(term, sOld, sNew)
				if !slices.Equal(EffSupport(renamed), ReplaceSlot(EffSupport(term), sOld, sNew)) {
					t.Fatalf("trial %d step %d RenameSlot(%d->%d) captured free slot!", trial, step, sOld, sNew)
				}
			}
		}
	}
}

func buildSlottedBenchmarkGraph(numClasses int) (*SlottedEGraph, uint32) {
	g := NewSlottedEGraph()
	p01 := SlotPerm{{0, 1}, {1, 0}}
	p12 := SlotPerm{{1, 2}, {2, 1}}
	p23 := SlotPerm{{2, 3}, {3, 2}}
	eid := uint32(1)
	var targetEdge uint32
	for c := 1; c <= numClasses; c++ {
		cid := uint32(c)
		g.AddBaseEdge(eid, cid, p01)
		eid++
		g.AddBaseEdge(eid, cid, p12)
		if c == numClasses/2 {
			targetEdge = eid
		}
		eid++
		if c%4 == 0 {
			g.AddBaseEdge(eid, cid, p23)
			eid++
		}
	}
	return g, targetEdge
}

func BenchmarkSlottedDRedDeleteVsRebuild(b *testing.B) {
	const numClasses = 256
	base, targetEdge := buildSlottedBenchmarkGraph(numClasses)
	targetClass := uint32(numClasses / 2)
	p12 := SlotPerm{{1, 2}, {2, 1}}

	// Both sub-benchmarks perform the identical incremental edit cycle (re-insert + delete
	// vs full RebuildSlottedFromBase) with zero StopTimer/StartTimer overhead.
	b.Run("Incremental_DeleteSlotEdge", func(b *testing.B) {
		g := base.Clone()
		g.DeleteSlotEdge(targetEdge)
		b.ReportAllocs()
		b.ResetTimer()
		var sink int
		for i := 0; i < b.N; i++ {
			g.AddBaseEdge(targetEdge, targetClass, p12)
			sink += g.DeleteSlotEdge(targetEdge)
		}
		_ = sink
	})

	b.Run("Full_RebuildSlottedFromBase", func(b *testing.B) {
		g := base.Clone()
		g.DeleteSlotEdge(targetEdge)
		b.ReportAllocs()
		b.ResetTimer()
		var sink int
		for i := 0; i < b.N; i++ {
			reb := g.RebuildSlottedFromBase()
			sink += len(reb.classSyms)
		}
		_ = sink
	})
}
