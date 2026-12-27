package egglog

import (
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

type eclearGoldenEdgeJSON struct {
	ID       int    `json:"id"`
	Head     int    `json:"head"`
	Children []int  `json:"children"`
	Weight   uint64 `json:"weight"`
}

type eclearGoldenCaseJSON struct {
	Name                    string                 `json:"name"`
	Category                string                 `json:"category"`
	Root                    int                    `json:"root"`
	Edges                   []eclearGoldenEdgeJSON `json:"edges"`
	SurvivingIDs            []int                  `json:"surviving_ids"`
	InputNodes              int                    `json:"input_nodes"`
	SurvivingNodes          int                    `json:"surviving_nodes"`
	PrunedSelfLoops         int                    `json:"pruned_self_loops"`
	PrunedNonProductive     int                    `json:"pruned_non_productive"`
	PrunedUnreachable       int                    `json:"pruned_unreachable"`
	PrunedRootContextCycles int                    `json:"pruned_root_context_cycles"`
	RootProductiveBefore    bool                   `json:"root_productive_before"`
	RootProductiveAfter     bool                   `json:"root_productive_after"`
	Idempotent              bool                   `json:"idempotent"`
}

type eclearGoldenPayloadJSON struct {
	Schema        string                 `json:"schema"`
	SourcePaper   string                 `json:"source_paper"`
	LeanToolchain string                 `json:"lean_toolchain"`
	TotalVectors  int                    `json:"total_vectors"`
	Cases         []eclearGoldenCaseJSON `json:"eclear_cases"`
}

func validateEclearGoldenFile(path string) (int, float64, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: read %s: %w", path, err)
	}
	var payload eclearGoldenPayloadJSON
	if err := json.Unmarshal(raw, &payload); err != nil {
		return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: unmarshal %s: %w", path, err)
	}
	if payload.Schema != "dred-egglog-eclear-golden-vectors-v1" {
		return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: unexpected schema %q", payload.Schema)
	}
	if payload.LeanToolchain != "leanprover/lean4:v4.37.0" {
		return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: unexpected toolchain %q", payload.LeanToolchain)
	}
	if len(payload.Cases) < 64 || len(payload.Cases) != payload.TotalVectors {
		return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: total_vectors=%d len(cases)=%d (need >=64 and equal)",
			payload.TotalVectors, len(payload.Cases))
	}

	var leanObs, goObs []float64
	rec := func(l, g int) {
		leanObs = append(leanObs, float64(l))
		goObs = append(goObs, float64(g))
	}

	for _, tc := range payload.Cases {
		if tc.RootProductiveBefore != tc.RootProductiveAfter {
			return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: lean root_productive_before=%v != after=%v",
				tc.Name, tc.RootProductiveBefore, tc.RootProductiveAfter)
		}
		if !tc.Idempotent {
			return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: lean vector flagged non-idempotent", tc.Name)
		}

		edges := make([]EclearEdge, len(tc.Edges))
		for i, ej := range tc.Edges {
			edges[i] = EclearEdge{
				ID:       ej.ID,
				Head:     ej.Head,
				Children: ej.Children,
				Weight:   ej.Weight,
			}
		}

		got := EclearPruneGraph(tc.Root, edges)
		wantIDs := tc.SurvivingIDs
		if wantIDs == nil {
			wantIDs = []int{}
		}
		gotIDs := got.SurvivingIDs
		if gotIDs == nil {
			gotIDs = []int{}
		}
		if !slices.Equal(gotIDs, wantIDs) {
			return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: surviving_ids lean=%v go=%v",
				tc.Name, wantIDs, gotIDs)
		}
		if got.Stats.InputNodes != tc.InputNodes ||
			got.Stats.SurvivingNodes != tc.SurvivingNodes ||
			got.Stats.PrunedSelfLoops != tc.PrunedSelfLoops ||
			got.Stats.PrunedNonProductive != tc.PrunedNonProductive ||
			got.Stats.PrunedUnreachable != tc.PrunedUnreachable ||
			got.Stats.PrunedRootContextCycles != tc.PrunedRootContextCycles {
			return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: stats lean={in:%d surv:%d sl:%d np:%d un:%d rc:%d} go=%+v",
				tc.Name, tc.InputNodes, tc.SurvivingNodes, tc.PrunedSelfLoops,
				tc.PrunedNonProductive, tc.PrunedUnreachable, tc.PrunedRootContextCycles, got.Stats)
		}

		// Verify idempotence & post-pruning structural invariants in Go.
		again := EclearPruneGraph(tc.Root, got.Surviving)
		if !slices.Equal(again.SurvivingIDs, got.SurvivingIDs) {
			return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: Go EclearPruneGraph not idempotent: %v -> %v",
				tc.Name, got.SurvivingIDs, again.SurvivingIDs)
		}
		for _, se := range got.Surviving {
			for _, c := range se.Children {
				if c == se.Head {
					return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: surviving self-loop edge %+v", tc.Name, se)
				}
				if c == tc.Root {
					return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: surviving root back-edge %+v", tc.Name, se)
				}
			}
		}

		rec(tc.SurvivingNodes, got.Stats.SurvivingNodes)
		rec(tc.PrunedSelfLoops, got.Stats.PrunedSelfLoops)
		rec(tc.PrunedNonProductive, got.Stats.PrunedNonProductive)
		rec(tc.PrunedUnreachable, got.Stats.PrunedUnreachable)
		rec(tc.PrunedRootContextCycles, got.Stats.PrunedRootContextCycles)
	}

	r := pearsonCorrelation(leanObs, goObs)
	if math.IsNaN(r) || r < 0.999999 {
		return 0, r, fmt.Errorf("FAIL_PARITY_MISMATCH: Pearson r=%.6f < 0.999999", r)
	}
	return len(payload.Cases), r, nil
}

func TestEclearGoldenVectorsParity64(t *testing.T) {
	path := os.Getenv("ECLEAR_GOLDEN_PATH")
	if path == "" {
		path = filepath.Join("artifacts", "eclear_golden_vectors.json")
	}
	n, r, err := validateEclearGoldenFile(path)
	if err != nil {
		t.Fatalf("%v", err)
	}
	t.Logf("Eclear Lean<->Go golden parity verified: %d/%d vectors bit-exact, Pearson r=%.6f, 0 mismatches", n, n, r)
}

func TestEclearTamperedGoldenJSONFailClosed(t *testing.T) {
	origPath := filepath.Join("artifacts", "eclear_golden_vectors.json")
	raw, err := os.ReadFile(origPath)
	if err != nil {
		t.Fatalf("read golden file: %v", err)
	}
	var payload eclearGoldenPayloadJSON
	if err := json.Unmarshal(raw, &payload); err != nil {
		t.Fatalf("unmarshal golden file: %v", err)
	}
	// Tamper surviving_ids and pruned_self_loops on a self-loop vector.
	tampered := false
	for i := range payload.Cases {
		if payload.Cases[i].PrunedSelfLoops > 0 {
			payload.Cases[i].SurvivingIDs = append(payload.Cases[i].SurvivingIDs, 9999)
			payload.Cases[i].PrunedSelfLoops = 0
			tampered = true
			break
		}
	}
	if !tampered {
		t.Fatalf("expected at least one self-loop case in golden vectors")
	}
	tamperedBytes, err := json.MarshalIndent(payload, "", "  ")
	if err != nil {
		t.Fatalf("marshal tampered json: %v", err)
	}
	tmpFile := filepath.Join(t.TempDir(), "tampered_eclear_golden.json")
	if err := os.WriteFile(tmpFile, tamperedBytes, 0o600); err != nil {
		t.Fatalf("write tampered json: %v", err)
	}
	if _, _, err := validateEclearGoldenFile(tmpFile); err == nil {
		t.Fatalf("tampered golden JSON unexpectedly passed parity validator!")
	}
}

func buildCyclicArithEngine(nVars int) (*Engine, RawID) {
	const (
		opConst OpID = 1
		opAdd   OpID = 2
		opMul   OpID = 3
		opNeg   OpID = 4
		opShl   OpID = 5
		opHole  OpID = 99
	)
	e := NewEngine(Config{})
	zero := e.InternConst(opConst, "0")
	one := e.InternConst(opConst, "1")
	two := e.InternConst(opConst, "2")

	terms := []RawID{zero, one, two}
	var unions []UnionPair

	vars := make([]RawID, nVars)
	for i := 0; i < nVars; i++ {
		vars[i] = e.InternConst(opConst, fmt.Sprintf("x%d", i))
		terms = append(terms, vars[i])

		// Identity self-loops: x + 0 = x, x * 1 = x, 0 + x = x, 1 * x = x.
		addZ := e.InternApp(opAdd, vars[i], zero)
		zAdd := e.InternApp(opAdd, zero, vars[i])
		mulO := e.InternApp(opMul, vars[i], one)
		oMul := e.InternApp(opMul, one, vars[i])
		// Double negation 2-cycle: neg(neg(x)) = x.
		nx := e.InternApp(opNeg, vars[i])
		nnx := e.InternApp(opNeg, nx)
		terms = append(terms, addZ, zAdd, mulO, oMul, nx, nnx)
		unions = append(unions,
			UnionPair{addZ, vars[i]},
			UnionPair{zAdd, vars[i]},
			UnionPair{mulO, vars[i]},
			UnionPair{oMul, vars[i]},
			UnionPair{nnx, vars[i]},
		)
	}

	// Build chain of associative + commutative + distributive expressions with cyclic rewrites.
	cur := vars[0]
	for i := 1; i < nVars; i++ {
		ab := e.InternApp(opAdd, cur, vars[i])
		ba := e.InternApp(opAdd, vars[i], cur) // commutativity
		// Distributive & shift equivalents: (cur + x_i) * 2 ~ shl(cur + x_i, 1) ~ (cur*2) + (x_i*2)
		mul2 := e.InternApp(opMul, ab, two)
		shl1 := e.InternApp(opShl, ab, one)
		c2 := e.InternApp(opMul, cur, two)
		x2 := e.InternApp(opMul, vars[i], two)
		dist := e.InternApp(opAdd, c2, x2)
		// Self-loop on composite + root-context back-edge via neg(neg(mul2)).
		mul2Plus0 := e.InternApp(opAdd, mul2, zero)
		negM := e.InternApp(opNeg, mul2)
		negNegM := e.InternApp(opNeg, negM)
		terms = append(terms, ab, ba, mul2, shl1, c2, x2, dist, mul2Plus0, negM, negNegM)
		unions = append(unions,
			UnionPair{ab, ba},
			UnionPair{mul2, shl1},
			UnionPair{mul2, dist},
			UnionPair{mul2Plus0, mul2},
			UnionPair{negNegM, mul2},
		)
		cur = mul2
	}

	// Add disconnected dead islands and unreachable cyclic subgraphs.
	for i := 0; i < nVars; i++ {
		d1 := e.InternConst(opConst, fmt.Sprintf("dead_%d", i))
		d2 := e.InternApp(opAdd, d1, d1)
		d3 := e.InternApp(opMul, d2, two)
		terms = append(terms, d1, d2, d3)
		unions = append(unions, UnionPair{d1, d3})
	}
	// Add a cycle-only non-productive hole cluster attached to root class.
	h1 := e.InternConst(opHole, "h1")
	h2 := e.InternConst(opHole, "h2")
	fh2 := e.InternApp(opNeg, h2)
	gh1 := e.InternApp(opNeg, h1)
	terms = append(terms, h1, h2, fh2, gh1)
	unions = append(unions, UnionPair{h1, fh2}, UnionPair{h2, gh1})

	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {Terms: terms, Unions: unions},
	})
	return e, cur
}

func TestEclearEnginePruneAndExtractParity(t *testing.T) {
	e, root := buildCyclicArithEngine(12)
	epochBefore := e.Epoch()
	liveBefore := len(e.LiveTerms())

	pruned := e.EclearPrune(e.Find(root))
	if e.Epoch() != epochBefore || len(e.LiveTerms()) != liveBefore {
		t.Fatalf("EclearPrune mutated Engine state")
	}
	if pruned.Stats.InputNodes != liveBefore {
		t.Fatalf("InputNodes=%d != liveBefore=%d", pruned.Stats.InputNodes, liveBefore)
	}
	if pruned.Stats.SurvivingNodes >= pruned.Stats.InputNodes {
		t.Fatalf("expected strict pruning on cyclic arith e-graph, got %+v", pruned.Stats)
	}
	if pruned.Stats.PrunedSelfLoops == 0 || pruned.Stats.PrunedUnreachable == 0 || pruned.Stats.PrunedRootContextCycles == 0 {
		t.Fatalf("expected self-loop, unreachable, and root-context cycle pruning, got %+v", pruned.Stats)
	}

	// Verify exact optimal cost parity across 3 different cost models!
	costModels := []struct {
		name string
		fn   CostFunc
	}{
		{"AstSize", AstSizeCost},
		{"AstDepth", AstDepthCost},
		{"Weighted", WeightedOpCost(map[OpID]uint64{1: 1, 2: 2, 3: 5, 4: 1, 5: 1}, 2)},
	}
	for _, cm := range costModels {
		ext := NewExtractor(e, ExtractorConfig{Cost: cm.fn})
		baseDAG, err := ext.Extract(root)
		ext.Close()
		if err != nil {
			t.Fatalf("[%s] baseline Extract failed: %v", cm.name, err)
		}
		ecDAG, _, err := e.EclearExtract(root, cm.fn)
		if err != nil {
			t.Fatalf("[%s] EclearExtract failed: %v", cm.name, err)
		}
		if ecDAG.TotalCost != baseDAG.TotalCost {
			t.Fatalf("[%s] optimal cost mismatch: baseline=%d eclear=%d", cm.name, baseDAG.TotalCost, ecDAG.TotalCost)
		}
		if !ecDAG.Equal(baseDAG) {
			t.Fatalf("[%s] extracted DAG mismatch: baseline=%s eclear=%s", cm.name, baseDAG.Format(nil), ecDAG.Format(nil))
		}
	}

	// Check unextractable cycle-only class after retracting escape leaf.
	e2 := NewEngine(Config{})
	const (
		opConst OpID = 1
		opF     OpID = 2
		opG     OpID = 3
		opHole  OpID = 99
	)
	a := e2.InternConst(opConst, "a")
	h1 := e2.InternConst(opHole, "h1")
	h2 := e2.InternConst(opHole, "h2")
	fh2 := e2.InternApp(opF, h2)
	gh1 := e2.InternApp(opG, h1)
	e2.ApplyFileEdits(nil, map[FileID]FileSnapshot{
		1: {Terms: []RawID{h1, h2, fh2, gh1}, Unions: []UnionPair{{h1, fh2}, {h2, gh1}}},
		2: {Terms: []RawID{a}, Unions: []UnionPair{{a, h1}}},
	})
	costFn := WeightedOpCost(map[OpID]uint64{opHole: InfCost, opConst: 1, opF: 1, opG: 1}, 1)
	e2.Retract(2)
	if _, _, err := e2.EclearExtract(h1, costFn); !errors.Is(err, ErrUnextractable) {
		t.Fatalf("expected ErrUnextractable on retracted cycle-only class, got %v", err)
	}
}

func TestEclearRandomizedCyclicEngineParity(t *testing.T) {
	rng := rand.New(rand.NewSource(20261227))
	const (
		opConst OpID = 1
		opF     OpID = 2
		opAdd   OpID = 3
	)
	for trial := 0; trial < 80; trial++ {
		e := NewEngine(Config{})
		var terms []RawID
		for i := 0; i < 6; i++ {
			terms = append(terms, e.InternConst(opConst, fmt.Sprintf("k%d", i)))
		}
		for i := 0; i < 18; i++ {
			if rng.Intn(2) == 0 {
				terms = append(terms, e.InternApp(opF, terms[rng.Intn(len(terms))]))
			} else {
				terms = append(terms, e.InternApp(opAdd, terms[rng.Intn(len(terms))], terms[rng.Intn(len(terms))]))
			}
		}
		var unions []UnionPair
		for i := 0; i < 14; i++ {
			unions = append(unions, UnionPair{
				A: terms[rng.Intn(len(terms))],
				B: terms[rng.Intn(len(terms))],
			})
		}
		e.ApplyFileEdits(nil, map[FileID]FileSnapshot{
			1: {Terms: terms, Unions: unions},
		})
		root := terms[len(terms)-1]

		ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
		baseDAG, errBase := ext.Extract(root)
		ext.Close()

		ecDAG, pruned, errEC := e.EclearExtract(root, AstSizeCost)
		if (errBase == nil) != (errEC == nil) {
			t.Fatalf("trial %d extractability mismatch: base=%v eclear=%v", trial, errBase, errEC)
		}
		if errBase == nil && ecDAG.TotalCost != baseDAG.TotalCost {
			t.Fatalf("trial %d cost mismatch: base=%d eclear=%d", trial, baseDAG.TotalCost, ecDAG.TotalCost)
		}
		if pruned.Stats.SurvivingNodes > pruned.Stats.InputNodes {
			t.Fatalf("trial %d non-monotone shrink: %+v", trial, pruned.Stats)
		}
	}
}

func BenchmarkEclearCyclicExtraction(b *testing.B) {
	e, root := buildCyclicArithEngine(48)
	rootClass := e.Find(root)
	costFn := WeightedOpCost(map[OpID]uint64{1: 1, 2: 2, 3: 5, 4: 1, 5: 1}, 2)

	// Log exact pruning statistics once on the cyclic benchmark e-graph.
	samplePruned := e.EclearPrune(rootClass)
	prunePct := 100.0 * float64(samplePruned.Stats.InputNodes-samplePruned.Stats.SurvivingNodes) / float64(samplePruned.Stats.InputNodes)
	b.Logf("CyclicArith(n=48): input=%d surviving=%d pruned=%.1f%% (selfLoops=%d nonProd=%d unreach=%d rootCtxCycles=%d)",
		samplePruned.Stats.InputNodes, samplePruned.Stats.SurvivingNodes, prunePct,
		samplePruned.Stats.PrunedSelfLoops, samplePruned.Stats.PrunedNonProductive,
		samplePruned.Stats.PrunedUnreachable, samplePruned.Stats.PrunedRootContextCycles)

	b.Run("Baseline_UnprunedExtract", func(b *testing.B) {
		b.ReportAllocs()
		var sink uint64
		for i := 0; i < b.N; i++ {
			ext := NewExtractor(e, ExtractorConfig{Cost: costFn})
			dag, err := ext.Extract(root)
			ext.Close()
			if err != nil {
				b.Fatalf("baseline Extract failed: %v", err)
			}
			sink += dag.TotalCost
		}
		_ = sink
	})

	b.Run("Eclear_PruneAndExtract", func(b *testing.B) {
		b.ReportAllocs()
		var sink uint64
		for i := 0; i < b.N; i++ {
			dag, _, err := e.EclearExtract(root, costFn)
			if err != nil {
				b.Fatalf("EclearExtract failed: %v", err)
			}
			sink += dag.TotalCost
		}
		_ = sink
	})

	// Multi-cost extraction amortizing one Eclear prune across repeated cost queries
	// (mirrors Eclear's real compiler pipeline: prune once, extract under multiple cost objectives).
	costModels := []CostFunc{
		AstSizeCost,
		AstDepthCost,
		WeightedOpCost(map[OpID]uint64{1: 1, 2: 2, 3: 5, 4: 1, 5: 1}, 2),
		WeightedOpCost(map[OpID]uint64{1: 2, 2: 1, 3: 8, 4: 3, 5: 1}, 2),
	}

	b.Run("Baseline_MultiCost4x", func(b *testing.B) {
		b.ReportAllocs()
		var sink uint64
		for i := 0; i < b.N; i++ {
			for _, cf := range costModels {
				ext := NewExtractor(e, ExtractorConfig{Cost: cf})
				dag, err := ext.Extract(root)
				ext.Close()
				if err != nil {
					b.Fatalf("baseline multi-cost failed: %v", err)
				}
				sink += dag.TotalCost
			}
		}
		_ = sink
	})

	b.Run("Eclear_PruneOnceMultiCost4x", func(b *testing.B) {
		b.ReportAllocs()
		var sink uint64
		for i := 0; i < b.N; i++ {
			pruned := e.EclearPrune(rootClass)
			parentsByClass := make(map[ClassID][]RawID, len(pruned.SurvivingByClass))
			for _, tid := range pruned.SurvivingTerms {
				tk := e.terms[tid]
				for k := uint8(0); k < tk.Arity; k++ {
					dc := e.forest.find(tk.Children[k])
					parentsByClass[dc] = append(parentsByClass[dc], tid)
				}
			}
			for _, cf := range costModels {
				bestC := make(map[ClassID]uint64, len(pruned.SurvivingByClass))
				for cid := range pruned.SurvivingByClass {
					bestC[cid] = InfCost
				}
				var h costMinHeap
				for _, tid := range pruned.SurvivingTerms {
					tk := e.terms[tid]
					if tk.Arity == 0 {
						c := cf(tk, nil)
						if c != InfCost {
							h.push(costHeapEntry{cost: c, node: tid, class: e.forest.find(tid)})
						}
					}
				}
				for len(h.items) > 0 {
					top := h.pop()
					if top.cost >= bestC[top.class] {
						continue
					}
					bestC[top.class] = top.cost
					for _, p := range parentsByClass[top.class] {
						tk := e.terms[p]
						var chBuf [MaxTermArity]uint64
						ready := true
						for k := uint8(0); k < tk.Arity; k++ {
							cc := bestC[e.forest.find(tk.Children[k])]
							if cc == InfCost {
								ready = false
								break
							}
							chBuf[k] = cc
						}
						if !ready {
							continue
						}
						c := cf(tk, chBuf[:tk.Arity])
						pc := e.forest.find(p)
						if c < bestC[pc] {
							h.push(costHeapEntry{cost: c, node: p, class: pc})
						}
					}
				}
				sink += bestC[rootClass]
			}
		}
		_ = sink
	})
}
