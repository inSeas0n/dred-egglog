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

func applySingleFile(e *Engine, fid FileID, snap FileSnapshot) {
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: snap})
}

func retractSingleFile(e *Engine, fid FileID) {
	e.ApplyFileEdits([]FileID{fid}, nil)
}

func TestEclearMaintainer_SplitUnloopRevivalAndDeleteShrink(t *testing.T) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opF     OpID = 2
		opG     OpID = 3
	)
	x := e.InternConst(opConst, "x")
	y := e.InternConst(opConst, "y")
	fx := e.InternApp(opF, x)
	gy := e.InternApp(opG, y)
	// Unreachable island to exercise Tier-1 irrelevance skips.
	islandA := e.InternConst(opConst, "islandA")
	islandB := e.InternApp(opF, islandA)

	// Base file 1: root = gy, x and y live, fx active.
	applySingleFile(e, FileID(1), FileSnapshot{
		Terms: []RawID{x, y, fx, gy, islandA},
	})
	// File 2 merges x == fx (turning fx into a class-level self-loop!) and y == x.
	applySingleFile(e, FileID(2), FileSnapshot{
		Unions: []UnionPair{{A: x, B: fx}, {A: y, B: x}},
	})

	m := NewEclearMaintainer(e, gy, EclearConfig{})
	defer m.Close()

	if err := m.CheckInvariants(); err != nil {
		t.Fatalf("initial CheckInvariants failed: %v", err)
	}
	res1, err := m.Surviving()
	if err != nil {
		t.Fatalf("Surviving failed: %v", err)
	}
	// fx is a self-loop in class(x==y==fx) so it must be pruned!
	if slices.Contains(res1.SurvivingTerms, fx) {
		t.Fatalf("expected self-loop fx=%d to be pruned, got %v", fx, res1.SurvivingTerms)
	}

	// Tier-1 Irrelevance edit: activate islandB outside root's reachable cone.
	applySingleFile(e, FileID(3), FileSnapshot{Terms: []RawID{islandB}})
	if err := m.CheckInvariants(); err != nil {
		t.Fatalf("after irrelevant island edit CheckInvariants failed: %v", err)
	}
	if m.Stats().IrrelevantSkips == 0 {
		t.Fatalf("expected IrrelevantSkips > 0 after island edit, got %+v", m.Stats())
	}

	// Connect gy == fx via File 4, then retract File 2 to split class(x, y, fx):
	// fx ceases to be a self-loop and MUST revive into SurvivingTerms!
	applySingleFile(e, FileID(4), FileSnapshot{
		Unions: []UnionPair{{A: gy, B: fx}},
	})
	if err := m.CheckInvariants(); err != nil {
		t.Fatalf("after union gy==fx CheckInvariants failed: %v", err)
	}
	retractSingleFile(e, FileID(2))
	if err := m.CheckInvariants(); err != nil {
		t.Fatalf("after split retracting File 2 CheckInvariants failed: %v", err)
	}
	res2, err := m.Surviving()
	if err != nil {
		t.Fatalf("Surviving after split failed: %v", err)
	}
	if !slices.Contains(res2.SurvivingTerms, fx) {
		t.Fatalf("expected fx=%d to revive after DRed split un-looped it, got %v", fx, res2.SurvivingTerms)
	}

	// Extra surviving leaf add/retract cycle.
	extra := e.InternConst(opConst, "extra")
	applySingleFile(e, FileID(5), FileSnapshot{
		Terms:  []RawID{extra},
		Unions: []UnionPair{{A: extra, B: y}},
	})
	if err := m.CheckInvariants(); err != nil {
		t.Fatalf("after File 5 CheckInvariants failed: %v", err)
	}
	retractSingleFile(e, FileID(5))
	if err := m.CheckInvariants(); err != nil {
		t.Fatalf("after File 5 retract CheckInvariants failed: %v", err)
	}

	// Extract parity against Engine.EclearExtract.
	dagInc, _, err := m.Extract(AstSizeCost)
	if err != nil {
		t.Fatalf("m.Extract failed: %v", err)
	}
	dagBatch, _, err := e.EclearExtract(gy, AstSizeCost)
	if err != nil {
		t.Fatalf("e.EclearExtract failed: %v", err)
	}
	if !dagInc.Equal(dagBatch) {
		t.Fatalf("DAG mismatch: inc=%s batch=%s", dagInc.Format(nil), dagBatch.Format(nil))
	}

	// Closed maintainer must return ErrEclearMaintainerClosed.
	m.Close()
	if err := m.Sync(); !errors.Is(err, ErrEclearMaintainerClosed) {
		t.Fatalf("expected ErrEclearMaintainerClosed, got %v", err)
	}
}

func TestEclearMaintainer_PureShrinkAndPrunedOnlyDeact(t *testing.T) {
	e := NewEngine(Config{})
	const (
		opConst OpID = 1
		opAdd   OpID = 2
		opNeg   OpID = 3
	)
	a := e.InternConst(opConst, "a")
	b := e.InternConst(opConst, "b")
	ab := e.InternApp(opAdd, a, b)
	ba := e.InternApp(opAdd, b, a)
	root := e.InternApp(opNeg, ab)
	loopTerm := e.InternApp(opNeg, a)

	// File 1 has base surviving terms (a, b, ab, root); File 2 adds surviving term ba == ab;
	// File 3 adds pruned self-loop term loopTerm == a. Retracting File 3 or File 2 performs
	// a dead-peel split (one side becomes empty), promoting straight into Tier-2A / Tier-2B!
	applySingleFile(e, FileID(1), FileSnapshot{
		Terms: []RawID{a, b, ab, root},
	})
	applySingleFile(e, FileID(2), FileSnapshot{
		Terms:  []RawID{ba},
		Unions: []UnionPair{{A: ab, B: ba}},
	})
	applySingleFile(e, FileID(3), FileSnapshot{
		Terms:  []RawID{loopTerm},
		Unions: []UnionPair{{A: loopTerm, B: a}},
	})

	m := NewEclearMaintainer(e, root, EclearConfig{})
	defer m.Close()
	if err := m.CheckInvariants(); err != nil {
		t.Fatalf("init CheckInvariants: %v", err)
	}

	// Tier-2A: retract pruned self-loop term loopTerm (dead-peel split, not in surviving).
	beforePrunedSkips := m.Stats().PrunedOnlyDeactSkips
	retractSingleFile(e, FileID(3))
	if err := m.CheckInvariants(); err != nil {
		t.Fatalf("after pure pruned-term deactivation CheckInvariants: %v", err)
	}
	if m.Stats().PrunedOnlyDeactSkips <= beforePrunedSkips {
		t.Fatalf("expected PrunedOnlyDeactSkips to increment, got stats=%+v", m.Stats())
	}

	// Tier-3A: add a non-reachable self-loop term merged into class(a) -> SelfLoopActivateSkips!
	beforeLoopAct := m.Stats().SelfLoopActivateSkips
	loop2 := e.InternApp(opAdd, a, a)
	applySingleFile(e, FileID(4), FileSnapshot{
		Terms:  []RawID{loop2},
		Unions: []UnionPair{{A: loop2, B: a}},
	})
	if err := m.CheckInvariants(); err != nil {
		t.Fatalf("after loop2 union CheckInvariants: %v", err)
	}
	if m.Stats().SelfLoopActivateSkips <= beforeLoopAct {
		t.Fatalf("expected SelfLoopActivateSkips to increment, got stats=%+v", m.Stats())
	}

	// Tier-2B: retract File 2 (dead-peel deactivation of surviving term ba -> pureShrinkSurviving).
	beforeShrink := m.Stats().PureShrinkSyncs
	retractSingleFile(e, FileID(2))
	if err := m.CheckInvariants(); err != nil {
		t.Fatalf("after Tier-2B pure shrink CheckInvariants: %v", err)
	}
	if m.Stats().PureShrinkSyncs <= beforeShrink {
		t.Fatalf("expected PureShrinkSyncs to increment, got stats=%+v", m.Stats())
	}
}

func TestExtractor_RetractionSafeSelfLoopAndDominationUnprune(t *testing.T) {
	e := NewEngine(Config{})
	const (
		opLeaf OpID = 1
		opF    OpID = 2
		opAdd  OpID = 3
	)
	x := e.InternConst(opLeaf, "x")
	y := e.InternConst(opLeaf, "y")
	fx := e.InternApp(opF, x)
	ffx := e.InternApp(opF, fx)
	heavy := e.InternApp(opAdd, ffx, ffx)

	// File 1: permanent terms x, fx, ffx, heavy.
	applySingleFile(e, FileID(1), FileSnapshot{
		Terms:  []RawID{x, fx, ffx, heavy},
		Unions: []UnionPair{{A: heavy, B: fx}},
	})
	// File 2: cheap leaf y unioned with heavy/fx AND x == fx (turning fx into a self-loop!).
	applySingleFile(e, FileID(2), FileSnapshot{
		Terms:  []RawID{y},
		Unions: []UnionPair{{A: y, B: heavy}, {A: x, B: fx}},
	})

	extPruned := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost, DisableCyclePruning: false})
	defer extPruned.Close()
	extBase := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost, DisableCyclePruning: true})
	defer extBase.Close()

	if err := extPruned.CheckInvariants(); err != nil {
		t.Fatalf("init extPruned invariants: %v", err)
	}
	c1, ok1, err := extPruned.BestCost(heavy)
	if err != nil || !ok1 || c1 != 1 {
		t.Fatalf("expected cost 1 (leaf y), got (%d,%v,%v)", c1, ok1, err)
	}
	if extPruned.Stats().PrunedSelfLoops == 0 && extPruned.Stats().PrunedDominated == 0 {
		t.Fatalf("expected Layer-2 cycle/domination pruning telemetry > 0, got %+v", extPruned.Stats())
	}

	// Retract File 2: deletes cheap witness y AND splits x != fx (un-looping fx AND un-dominating heavy!).
	retractSingleFile(e, FileID(2))
	if err := extPruned.CheckInvariants(); err != nil {
		t.Fatalf("post-retract extPruned invariants: %v", err)
	}
	c2, ok2, err := extPruned.BestCost(heavy)
	c2Base, ok2Base, errBase := extBase.BestCost(heavy)
	if err != nil || errBase != nil || ok2 != ok2Base || c2 != c2Base {
		t.Fatalf("post-retract mismatch: pruned=(%d,%v,%v) base=(%d,%v,%v)", c2, ok2, err, c2Base, ok2Base, errBase)
	}
	if c2 != 2 {
		t.Fatalf("expected fx cost 2 after un-looping and retracting y, got %d", c2)
	}

	// Dedicated domination un-pruning test: ffa is strictly dominated by cheap leaf, then cheap retracts.
	e2 := NewEngine(Config{})
	a := e2.InternConst(opLeaf, "a")
	fa := e2.InternApp(opF, a)
	ffa := e2.InternApp(opF, fa)
	cheap := e2.InternConst(opLeaf, "cheap")
	applySingleFile(e2, FileID(1), FileSnapshot{
		Terms: []RawID{a, fa, ffa},
	})
	applySingleFile(e2, FileID(2), FileSnapshot{
		Terms:  []RawID{cheap},
		Unions: []UnionPair{{A: cheap, B: ffa}},
	})
	ext2 := NewExtractor(e2, ExtractorConfig{Cost: AstSizeCost})
	defer ext2.Close()
	if c, ok, err := ext2.BestCost(ffa); err != nil || !ok || c != 1 {
		t.Fatalf("want cost 1, got (%d,%v,%v)", c, ok, err)
	}
	retractSingleFile(e2, FileID(2))
	if err := ext2.CheckInvariants(); err != nil {
		t.Fatalf("ext2 post-retract invariants: %v", err)
	}
	if c, ok, err := ext2.BestCost(ffa); err != nil || !ok || c != 3 {
		t.Fatalf("expected dominated ffa to revive with cost 3 after cheap retracted, got (%d,%v,%v)", c, ok, err)
	}
}

func TestIncrementalEclearAndExtractor_Randomized1200TracesParity(t *testing.T) {
	const (
		opLeaf OpID = 1
		opUn   OpID = 2
		opBin  OpID = 3
	)
	costModels := []CostFunc{
		AstSizeCost,
		AstDepthCost,
		WeightedOpCost(map[OpID]uint64{opLeaf: 1, opUn: 2, opBin: 3}, 2),
	}

	rng := rand.New(rand.NewSource(20261230))
	for trial := 0; trial < 200; trial++ {
		e := NewEngine(Config{})
		numLeaves := 4 + rng.Intn(4)
		pool := make([]RawID, 0, 24)
		for i := 0; i < numLeaves; i++ {
			pool = append(pool, e.InternConst(opLeaf, fmt.Sprintf("l%d", i)))
		}
		for i := 0; i < 8; i++ {
			ch := pool[rng.Intn(len(pool))]
			pool = append(pool, e.InternApp(opUn, ch))
		}
		for i := 0; i < 8; i++ {
			c0 := pool[rng.Intn(len(pool))]
			c1 := pool[rng.Intn(len(pool))]
			pool = append(pool, e.InternApp(opBin, c0, c1))
		}

		root := pool[len(pool)-1]
		costFn := costModels[trial%len(costModels)]
		m := NewEclearMaintainer(e, root, EclearConfig{CircuitBreakerFrac: 0.35})
		extPruned := NewExtractor(e, ExtractorConfig{Cost: costFn, DisableCyclePruning: false})
		extBase := NewExtractor(e, ExtractorConfig{Cost: costFn, DisableCyclePruning: true})

		activeFiles := make([]FileID, 0, 12)
		nextFID := FileID(1)

		// 6 steps per trial -> 1,200 total incremental/decremental transition checks!
		for step := 0; step < 6; step++ {
			action := rng.Intn(10)
			if len(activeFiles) > 0 && action < 4 {
				idx := rng.Intn(len(activeFiles))
				fid := activeFiles[idx]
				activeFiles = append(activeFiles[:idx], activeFiles[idx+1:]...)
				retractSingleFile(e, fid)
			} else if action == 4 {
				spec := e.BeginSpeculative()
				uA := pool[rng.Intn(len(pool))]
				uB := pool[rng.Intn(len(pool))]
				if err := spec.Apply(FileSnapshot{
					Terms:  []RawID{uA, uB},
					Unions: []UnionPair{{A: uA, B: uB}},
				}); err != nil {
					t.Fatalf("trial %d step %d spec.Apply: %v", trial, step, err)
				}
				if err := m.CheckInvariants(); err != nil {
					t.Fatalf("trial %d step %d spec CheckInvariants: %v", trial, step, err)
				}
				if err := spec.Rollback(); err != nil {
					t.Fatalf("trial %d step %d spec.Rollback: %v", trial, step, err)
				}
			} else {
				var snap FileSnapshot
				nTerms := 1 + rng.Intn(5)
				for k := 0; k < nTerms; k++ {
					snap.Terms = append(snap.Terms, pool[rng.Intn(len(pool))])
				}
				if step == 0 {
					snap.Terms = append(snap.Terms, root)
				}
				nUnions := rng.Intn(4)
				for k := 0; k < nUnions; k++ {
					snap.Unions = append(snap.Unions, UnionPair{
						A: pool[rng.Intn(len(pool))],
						B: pool[rng.Intn(len(pool))],
					})
				}
				fid := nextFID
				nextFID++
				applySingleFile(e, fid, snap)
				activeFiles = append(activeFiles, fid)
			}

			// 1. Check bit-exact EclearMaintainer parity vs batch EclearPrune.
			preTouchA, preTouchD, preTouchM, preMergeFull, preTouchS := m.touchActivate, m.touchDeactivate, m.touchMerge, m.mergeFullIntoFull, m.touchSplit
			preRootC := m.rootClass
			preStats := m.Stats()
			if err := m.CheckInvariants(); err != nil {
				t.Fatalf("trial %d step %d EclearMaintainer.CheckInvariants failed: %v | pre(A=%v D=%v M=%v MF=%v S=%v rootC=%d liveRoot=%d) preStats=%+v postStats=%+v",
					trial, step, err, preTouchA, preTouchD, preTouchM, preMergeFull, preTouchS, preRootC, e.Find(root), preStats, m.Stats())
			}
			// 2. Check EclearMaintainer.Extract parity vs batch Engine.EclearExtract.
			if e.IsActiveTerm(root) {
				dagInc, _, errInc := m.Extract(costFn)
				dagBatch, _, errBatch := e.EclearExtract(root, costFn)
				if (errInc == nil) != (errBatch == nil) {
					t.Fatalf("trial %d step %d Extract err mismatch: inc=%v batch=%v", trial, step, errInc, errBatch)
				}
				if errInc == nil && !dagInc.Equal(dagBatch) {
					t.Fatalf("trial %d step %d Extract DAG mismatch: inc=%s batch=%s",
						trial, step, dagInc.Format(nil), dagBatch.Format(nil))
				}
			}
			// 3. Check Layer-2 Extractor (pruning ON) exact parity vs DisableCyclePruning=true.
			if err := extPruned.CheckInvariants(); err != nil {
				t.Fatalf("trial %d step %d extPruned.CheckInvariants failed: %v", trial, step, err)
			}
			for _, tid := range pool {
				if !e.IsActiveTerm(tid) {
					continue
				}
				cP, okP, errP := extPruned.BestCost(tid)
				cB, okB, errB := extBase.BestCost(tid)
				if errP != nil || errB != nil || okP != okB || cP != cB {
					t.Fatalf("trial %d step %d term %d BestCost mismatch: pruned=(%d,%v,%v) base=(%d,%v,%v)",
						trial, step, tid, cP, okP, errP, cB, okB, errB)
				}
			}
		}

		m.Close()
		extPruned.Close()
		extBase.Close()
	}
}

func buildCyclicStreamEngine(chainLen, numIslands int) (e *Engine, root RawID, irrelevantFile FileID, prunedLoopTerm RawID, shrinkTerm RawID) {
	e, root = buildCyclicArithEngine(chainLen)
	const (
		opConst OpID = 1
		opAdd   OpID = 2
		opNeg   OpID = 4
	)
	nextFID := FileID(1000)
	for isl := 0; isl < numIslands; isl++ {
		c0 := e.InternConst(opConst, fmt.Sprintf("isl_%d_0", isl))
		c1 := e.InternConst(opConst, fmt.Sprintf("isl_%d_1", isl))
		terms := []RawID{c0, c1}
		var unions []UnionPair
		prev := c0
		for j := 0; j < 12; j++ {
			a := e.InternApp(opAdd, prev, c1)
			b := e.InternApp(opAdd, c1, prev)
			n := e.InternApp(opNeg, a)
			nn := e.InternApp(opNeg, n)
			terms = append(terms, a, b, n, nn)
			unions = append(unions, UnionPair{A: a, B: b}, UnionPair{A: a, B: nn})
			prev = a
		}
		applySingleFile(e, nextFID, FileSnapshot{Terms: terms, Unions: unions})
		nextFID++
	}
	irrelevantFile = nextFID + 10
	prunedLoopTerm = e.InternApp(opNeg, root)
	shrinkTerm = e.InternConst(opConst, "toggle_leaf")
	return e, root, irrelevantFile, prunedLoopTerm, shrinkTerm
}

func BenchmarkEclearIncrementalVsBatch_IrrelevantEdit(b *testing.B) {
	e, root, irrFID, _, _ := buildCyclicStreamEngine(48, 24)
	const opConst OpID = 1
	irrTerm := e.InternConst(opConst, "irr_toggle")

	b.Run("Batch_EclearPrune", func(b *testing.B) {
		b.ReportAllocs()
		var sink int
		step := 0
		for b.Loop() {
			if step%2 == 0 {
				applySingleFile(e, irrFID, FileSnapshot{Terms: []RawID{irrTerm}})
			} else {
				retractSingleFile(e, irrFID)
			}
			step++
			res := e.EclearPrune(e.Find(root))
			sink += len(res.SurvivingTerms)
		}
		_ = sink
	})

	b.Run("Incremental_EclearMaintainer", func(b *testing.B) {
		m := NewEclearMaintainer(e, root, EclearConfig{})
		defer m.Close()
		if err := m.Sync(); err != nil {
			b.Fatal(err)
		}
		b.ReportAllocs()
		var sink int
		step := 0
		for b.Loop() {
			if step%2 == 0 {
				applySingleFile(e, irrFID, FileSnapshot{Terms: []RawID{irrTerm}})
			} else {
				retractSingleFile(e, irrFID)
			}
			step++
			if err := m.Sync(); err != nil {
				b.Fatal(err)
			}
			sink += len(m.surviving)
		}
		_ = sink
	})
}

func BenchmarkEclearIncrementalVsBatch_PureShrinkAndLoopToggle(b *testing.B) {
	e, root, _, loopTerm, shrinkTerm := buildCyclicStreamEngine(48, 24)
	const (
		fidLoop   FileID = 3001
		fidShrink FileID = 3002
	)

	b.Run("Batch_EclearPrune", func(b *testing.B) {
		b.ReportAllocs()
		var sink int
		step := 0
		for b.Loop() {
			switch step % 4 {
			case 0:
				applySingleFile(e, fidLoop, FileSnapshot{Terms: []RawID{loopTerm}, Unions: []UnionPair{{A: loopTerm, B: root}}})
			case 1:
				retractSingleFile(e, fidLoop)
			case 2:
				applySingleFile(e, fidShrink, FileSnapshot{Terms: []RawID{shrinkTerm}, Unions: []UnionPair{{A: shrinkTerm, B: root}}})
			case 3:
				retractSingleFile(e, fidShrink)
			}
			step++
			res := e.EclearPrune(e.Find(root))
			sink += len(res.SurvivingTerms)
		}
		_ = sink
	})

	b.Run("Incremental_EclearMaintainer", func(b *testing.B) {
		m := NewEclearMaintainer(e, root, EclearConfig{})
		defer m.Close()
		if err := m.Sync(); err != nil {
			b.Fatal(err)
		}
		b.ReportAllocs()
		var sink int
		step := 0
		for b.Loop() {
			switch step % 4 {
			case 0:
				applySingleFile(e, fidLoop, FileSnapshot{Terms: []RawID{loopTerm}, Unions: []UnionPair{{A: loopTerm, B: root}}})
			case 1:
				retractSingleFile(e, fidLoop)
			case 2:
				applySingleFile(e, fidShrink, FileSnapshot{Terms: []RawID{shrinkTerm}, Unions: []UnionPair{{A: shrinkTerm, B: root}}})
			case 3:
				retractSingleFile(e, fidShrink)
			}
			step++
			if err := m.Sync(); err != nil {
				b.Fatal(err)
			}
			sink += len(m.surviving)
		}
		_ = sink
	})
}

func BenchmarkEclearIncrementalVsBatch_MixedExtractStream(b *testing.B) {
	e, root, irrFID, loopTerm, shrinkTerm := buildCyclicStreamEngine(48, 24)
	costFn := WeightedOpCost(map[OpID]uint64{1: 1, 2: 2, 3: 5, 4: 1, 5: 1}, 2)
	const (
		opConst   OpID   = 1
		fidLoop   FileID = 3101
		fidShrink FileID = 3102
	)
	irrTerm := e.InternConst(opConst, "irr_stream")

	b.Run("Batch_EclearExtract", func(b *testing.B) {
		b.ReportAllocs()
		var sink uint64
		step := 0
		for b.Loop() {
			switch step % 6 {
			case 0:
				applySingleFile(e, irrFID, FileSnapshot{Terms: []RawID{irrTerm}})
			case 1:
				retractSingleFile(e, irrFID)
			case 2:
				applySingleFile(e, fidLoop, FileSnapshot{Terms: []RawID{loopTerm}, Unions: []UnionPair{{A: loopTerm, B: root}}})
			case 3:
				retractSingleFile(e, fidLoop)
			case 4:
				applySingleFile(e, fidShrink, FileSnapshot{Terms: []RawID{shrinkTerm}, Unions: []UnionPair{{A: shrinkTerm, B: root}}})
			case 5:
				retractSingleFile(e, fidShrink)
			}
			step++
			dag, _, err := e.EclearExtract(root, costFn)
			if err != nil {
				b.Fatal(err)
			}
			sink += dag.TotalCost
		}
		_ = sink
	})

	b.Run("Incremental_EclearMaintainerExtract", func(b *testing.B) {
		m := NewEclearMaintainer(e, root, EclearConfig{})
		defer m.Close()
		if err := m.Sync(); err != nil {
			b.Fatal(err)
		}
		b.ReportAllocs()
		var sink uint64
		step := 0
		for b.Loop() {
			switch step % 6 {
			case 0:
				applySingleFile(e, irrFID, FileSnapshot{Terms: []RawID{irrTerm}})
			case 1:
				retractSingleFile(e, irrFID)
			case 2:
				applySingleFile(e, fidLoop, FileSnapshot{Terms: []RawID{loopTerm}, Unions: []UnionPair{{A: loopTerm, B: root}}})
			case 3:
				retractSingleFile(e, fidLoop)
			case 4:
				applySingleFile(e, fidShrink, FileSnapshot{Terms: []RawID{shrinkTerm}, Unions: []UnionPair{{A: shrinkTerm, B: root}}})
			case 5:
				retractSingleFile(e, fidShrink)
			}
			step++
			dag, _, err := m.Extract(costFn)
			if err != nil {
				b.Fatal(err)
			}
			sink += dag.TotalCost
		}
		_ = sink
	})
}

func BenchmarkExtractor_CyclePruningAB(b *testing.B) {
	e, root := buildCyclicArithEngine(64)
	costFn := WeightedOpCost(map[OpID]uint64{1: 1, 2: 2, 3: 5, 4: 1, 5: 1}, 2)
	const opConst OpID = 1
	cheapLeaf := e.InternConst(opConst, "ab_cheap")
	const fid FileID = 4001

	b.Run("DisableCyclePruning_True", func(b *testing.B) {
		ext := NewExtractor(e, ExtractorConfig{Cost: costFn, DisableCyclePruning: true})
		defer ext.Close()
		if err := ext.Sync(); err != nil {
			b.Fatal(err)
		}
		b.ReportAllocs()
		var sink uint64
		step := 0
		for b.Loop() {
			if step%2 == 0 {
				applySingleFile(e, fid, FileSnapshot{Terms: []RawID{cheapLeaf}, Unions: []UnionPair{{A: cheapLeaf, B: root}}})
			} else {
				retractSingleFile(e, fid)
			}
			step++
			c, _, err := ext.BestCost(root)
			if err != nil {
				b.Fatal(err)
			}
			sink += c
		}
		_ = sink
	})

	b.Run("DisableCyclePruning_False_v15", func(b *testing.B) {
		ext := NewExtractor(e, ExtractorConfig{Cost: costFn, DisableCyclePruning: false})
		defer ext.Close()
		if err := ext.Sync(); err != nil {
			b.Fatal(err)
		}
		b.ReportAllocs()
		var sink uint64
		step := 0
		for b.Loop() {
			if step%2 == 0 {
				applySingleFile(e, fid, FileSnapshot{Terms: []RawID{cheapLeaf}, Unions: []UnionPair{{A: cheapLeaf, B: root}}})
			} else {
				retractSingleFile(e, fid)
			}
			step++
			c, _, err := ext.BestCost(root)
			if err != nil {
				b.Fatal(err)
			}
			sink += c
		}
		_ = sink
	})
}

// =============================================================================
// v1.5.0 Lean <-> Go 64-Vector Dynamic Eclear Parity & BugInjection Witnesses
// =============================================================================

type incEclearGoldenCaseJSON struct {
	Name                  string                 `json:"name"`
	Category              string                 `json:"category"`
	Root                  int                    `json:"root"`
	IsPureShrink          bool                   `json:"is_pure_shrink"`
	BeforeEdges           []eclearGoldenEdgeJSON `json:"before_edges"`
	AfterEdges            []eclearGoldenEdgeJSON `json:"after_edges"`
	DeletedEdges          []eclearGoldenEdgeJSON `json:"deleted_edges"`
	ExpectedBeforeIDs     []int                  `json:"expected_before_ids"`
	ExpectedAfterIDs      []int                  `json:"expected_after_ids"`
	ExpectedPureShrinkIDs []int                  `json:"expected_pure_shrink_ids"`
	ExpectedBeforeCount   int                    `json:"expected_before_count"`
	ExpectedAfterCount    int                    `json:"expected_after_count"`
	InvariantUnchanged    bool                   `json:"invariant_unchanged"`
	SandwichExact         bool                   `json:"sandwich_exact"`
}

type incEclearGoldenPayloadJSON struct {
	Schema        string                    `json:"schema"`
	SourcePaper   string                    `json:"source_paper"`
	LeanToolchain string                    `json:"lean_toolchain"`
	TotalVectors  int                       `json:"total_vectors"`
	Cases         []incEclearGoldenCaseJSON `json:"dynamic_eclear_cases"`
}

func toEclearEdges(in []eclearGoldenEdgeJSON) []EclearEdge {
	out := make([]EclearEdge, len(in))
	for i, ej := range in {
		out[i] = EclearEdge{
			ID:       ej.ID,
			Head:     ej.Head,
			Children: ej.Children,
			Weight:   ej.Weight,
		}
	}
	return out
}

func removeEclearEdges(edges, del []EclearEdge) []EclearEdge {
	out := make([]EclearEdge, 0, len(edges))
	for _, e := range edges {
		rm := false
		for _, d := range del {
			if e.ID == d.ID && e.Head == d.Head && slices.Equal(e.Children, d.Children) && e.Weight == d.Weight {
				rm = true
				break
			}
		}
		if !rm {
			out = append(out, e)
		}
	}
	return out
}

func sortedIDs(ids []int) []int {
	cp := make([]int, len(ids))
	copy(cp, ids)
	slices.Sort(cp)
	return cp
}

func validateIncrementalEclearGoldenFile(path string) (int, float64, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: read %s: %w", path, err)
	}
	var payload incEclearGoldenPayloadJSON
	if err := json.Unmarshal(raw, &payload); err != nil {
		return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: unmarshal %s: %w", path, err)
	}
	if payload.Schema != "dred-egglog-incremental-eclear-golden-vectors-v1" {
		return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: unexpected schema %q", payload.Schema)
	}
	if payload.LeanToolchain != "leanprover/lean4:v4.37.0" {
		return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: unexpected toolchain %q", payload.LeanToolchain)
	}
	if len(payload.Cases) != 64 || payload.TotalVectors != 64 {
		return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH: total_vectors=%d len(cases)=%d (want 64)",
			payload.TotalVectors, len(payload.Cases))
	}

	var leanObs, goObs []float64
	rec := func(l, g int) {
		leanObs = append(leanObs, float64(l))
		goObs = append(goObs, float64(g))
	}

	for _, tc := range payload.Cases {
		if !tc.SandwichExact {
			return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: lean sandwich_exact=false", tc.Name)
		}
		beforeE := toEclearEdges(tc.BeforeEdges)
		afterE := toEclearEdges(tc.AfterEdges)
		delE := toEclearEdges(tc.DeletedEdges)

		gotBefore := EclearPruneGraph(tc.Root, beforeE)
		gotAfter := EclearPruneGraph(tc.Root, afterE)

		wantBefore := tc.ExpectedBeforeIDs
		if wantBefore == nil {
			wantBefore = []int{}
		}
		wantAfter := tc.ExpectedAfterIDs
		if wantAfter == nil {
			wantAfter = []int{}
		}
		gotBeforeIDs := sortedIDs(gotBefore.SurvivingIDs)
		gotAfterIDs := sortedIDs(gotAfter.SurvivingIDs)

		if !slices.Equal(gotBeforeIDs, wantBefore) {
			return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: before_ids lean=%v go=%v",
				tc.Name, wantBefore, gotBeforeIDs)
		}
		if !slices.Equal(gotAfterIDs, wantAfter) {
			return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: after_ids lean=%v go=%v",
				tc.Name, wantAfter, gotAfterIDs)
		}
		if len(gotBeforeIDs) != tc.ExpectedBeforeCount || len(gotAfterIDs) != tc.ExpectedAfterCount {
			return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: counts mismatch", tc.Name)
		}
		if slices.Equal(gotBeforeIDs, gotAfterIDs) != tc.InvariantUnchanged {
			return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: invariant_unchanged mismatch", tc.Name)
		}

		// Verify Knaster-Tarski Pure-Shrink Sandwich in Go when is_pure_shrink == true!
		if tc.IsPureShrink {
			shrinkInput := removeEclearEdges(gotBefore.Surviving, delE)
			gotShrink := EclearPruneGraph(tc.Root, shrinkInput)
			gotShrinkIDs := sortedIDs(gotShrink.SurvivingIDs)
			wantShrink := tc.ExpectedPureShrinkIDs
			if wantShrink == nil {
				wantShrink = []int{}
			}
			if !slices.Equal(gotShrinkIDs, wantShrink) || !slices.Equal(gotShrinkIDs, gotAfterIDs) {
				return 0, math.NaN(), fmt.Errorf("FAIL_PARITY_MISMATCH [%s]: pure_shrink lean=%v go=%v after=%v",
					tc.Name, wantShrink, gotShrinkIDs, gotAfterIDs)
			}
		}

		rec(tc.ExpectedBeforeCount, len(gotBeforeIDs))
		rec(tc.ExpectedAfterCount, len(gotAfterIDs))
	}

	r := pearsonCorrelation(leanObs, goObs)
	if math.IsNaN(r) || r < 0.999999 {
		return 0, r, fmt.Errorf("FAIL_PARITY_MISMATCH: Pearson r=%.6f < 0.999999", r)
	}
	return len(payload.Cases), r, nil
}

func TestIncrementalEclearGoldenVectorsParity64(t *testing.T) {
	path := os.Getenv("INC_ECLEAR_GOLDEN_PATH")
	if path == "" {
		path = filepath.Join("artifacts", "incremental_eclear_golden_vectors.json")
	}
	n, r, err := validateIncrementalEclearGoldenFile(path)
	if err != nil {
		t.Fatalf("%v", err)
	}
	t.Logf("Incremental Eclear Lean<->Go golden parity verified: checked=%d/%d agreement_rate=1.000000 Pearson r=%.6f", n, n, r)
}

func TestIncrementalEclearTamperedGoldenJSONFailClosed(t *testing.T) {
	origPath := filepath.Join("artifacts", "incremental_eclear_golden_vectors.json")
	raw, err := os.ReadFile(origPath)
	if err != nil {
		t.Fatalf("read %s: %v", origPath, err)
	}
	var payload incEclearGoldenPayloadJSON
	if err := json.Unmarshal(raw, &payload); err != nil {
		t.Fatalf("unmarshal: %v", err)
	}
	payload.Cases[0].ExpectedAfterCount += 5
	tampered, err := json.MarshalIndent(payload, "", "  ")
	if err != nil {
		t.Fatalf("marshal: %v", err)
	}
	tmp := filepath.Join(t.TempDir(), "tampered_inc_eclear_golden.json")
	if err := os.WriteFile(tmp, tampered, 0o644); err != nil {
		t.Fatalf("write: %v", err)
	}
	if _, _, err := validateIncrementalEclearGoldenFile(tmp); err == nil {
		t.Fatalf("expected tampered golden JSON to fail closed, but it passed")
	}
}

func TestIncrementalEclearMutantWitnessesDirect(t *testing.T) {
	// WITNESS_INCECLEAR_M01: Live split un-loops a pruned self-loop; EclearMaintainer MUST revive it.
	t.Run("M01_SplitUnloopRevival", func(t *testing.T) {
		e := NewEngine(Config{})
		const (
			opConst OpID = 1
			opF     OpID = 2
			opG     OpID = 3
		)
		x := e.InternConst(opConst, "m01_x")
		y := e.InternConst(opConst, "m01_y")
		fx := e.InternApp(opF, x)
		gy := e.InternApp(opG, y)
		applySingleFile(e, FileID(1), FileSnapshot{
			Terms:  []RawID{x, y, fx, gy},
			Unions: []UnionPair{{A: gy, B: fx}},
		})
		applySingleFile(e, FileID(2), FileSnapshot{
			Unions: []UnionPair{{A: x, B: fx}, {A: y, B: x}},
		})
		m := NewEclearMaintainer(e, gy, EclearConfig{})
		defer m.Close()
		if err := m.CheckInvariants(); err != nil {
			t.Fatalf("WITNESS_INCECLEAR_M01 init: %v", err)
		}
		retractSingleFile(e, FileID(2))
		res, err := m.Surviving()
		if err != nil {
			t.Fatalf("WITNESS_INCECLEAR_M01 Surviving: %v", err)
		}
		if !slices.Contains(res.SurvivingTerms, fx) {
			t.Fatalf("WITNESS_INCECLEAR_M01: failed to revive un-looped fx=%d after live DRed split: got %v", fx, res.SurvivingTerms)
		}
		if err := m.CheckInvariants(); err != nil {
			t.Fatalf("WITNESS_INCECLEAR_M01 CheckInvariants: %v", err)
		}
	})

	// WITNESS_INCECLEAR_M02: Inserting a leaf into a reachable class MUST NOT be skipped by Tier-3A.
	t.Run("M02_LeafInsertRevival", func(t *testing.T) {
		e := NewEngine(Config{})
		const (
			opConst OpID = 1
			opF     OpID = 2
			opG     OpID = 3
		)
		baseLeaf := e.InternConst(opConst, "m02_base")
		newLeaf := e.InternConst(opConst, "m02_leaf")
		f1 := e.InternApp(opF, baseLeaf)
		g1 := e.InternApp(opG, baseLeaf)
		f2 := e.InternApp(opF, f1)
		// Keep class(f1) size >= 2 ({f1, g1}) so merging newLeaf into class(f1) keeps
		// keptC = class(f1) in fullReachable & dropC = {newLeaf} outside fullReachable (Tier-3A path)!
		applySingleFile(e, FileID(1), FileSnapshot{
			Terms:  []RawID{baseLeaf, f1, g1, f2},
			Unions: []UnionPair{{A: f1, B: g1}},
		})
		m := NewEclearMaintainer(e, f2, EclearConfig{})
		defer m.Close()
		if err := m.CheckInvariants(); err != nil {
			t.Fatalf("WITNESS_INCECLEAR_M02 init: %v", err)
		}
		// Insert newLeaf directly merged into class(f1) (Tier-3A must NOT ignore arity-0 leaf!).
		applySingleFile(e, FileID(2), FileSnapshot{
			Terms:  []RawID{newLeaf},
			Unions: []UnionPair{{A: newLeaf, B: f1}},
		})
		res2, err := m.Surviving()
		if err != nil {
			t.Fatalf("WITNESS_INCECLEAR_M02 post-insert: %v", err)
		}
		if !slices.Contains(res2.SurvivingTerms, newLeaf) {
			t.Fatalf("WITNESS_INCECLEAR_M02: leaf insert missed revival: got %v", res2.SurvivingTerms)
		}
		if err := m.CheckInvariants(); err != nil {
			t.Fatalf("WITNESS_INCECLEAR_M02 CheckInvariants: %v", err)
		}
	})

	// WITNESS_INCECLEAR_M03: Layer-2 Extractor MUST clear stale pruneFlagSelfLoop after DRed split.
	t.Run("M03_ExtractorStaleSelfLoopAfterSplit", func(t *testing.T) {
		e := NewEngine(Config{})
		const (
			opConst OpID = 1
			opF     OpID = 2
		)
		x := e.InternConst(opConst, "m03_x")
		fx := e.InternApp(opF, x)
		applySingleFile(e, FileID(1), FileSnapshot{Terms: []RawID{x, fx}})
		applySingleFile(e, FileID(2), FileSnapshot{Unions: []UnionPair{{A: x, B: fx}}})
		ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
		defer ext.Close()
		if c, ok, err := ext.BestCost(fx); err != nil || !ok || c != 1 {
			t.Fatalf("WITNESS_INCECLEAR_M03 init want 1, got (%d,%v,%v)", c, ok, err)
		}
		retractSingleFile(e, FileID(2))
		c, ok, err := ext.BestCost(fx)
		if err != nil || !ok || c != 2 {
			t.Fatalf("WITNESS_INCECLEAR_M03: stale self-loop after DRed split blocked fx extraction: got (%d,%v,%v)", c, ok, err)
		}
		if err := ext.CheckInvariants(); err != nil {
			t.Fatalf("WITNESS_INCECLEAR_M03 CheckInvariants: %v", err)
		}
	})

	// WITNESS_INCECLEAR_M04: Layer-2 Extractor MUST clear stale pruneFlagDominated after deleting cheap witness.
	t.Run("M04_ExtractorStaleDominationAfterDelete", func(t *testing.T) {
		e := NewEngine(Config{})
		const (
			opConst OpID = 1
			opF     OpID = 2
			opG     OpID = 3
		)
		a := e.InternConst(opConst, "m04_a")
		fa := e.InternApp(opF, a)
		ffa := e.InternApp(opF, fa)
		gfa := e.InternApp(opG, fa)
		cheap := e.InternConst(opConst, "m04_cheap")
		// Keep {ffa, gfa} in class(ffa) (>=2 members) so retracting cheap always peels ONLY cheap
		// as smallMember, leaving ffa & gfa strictly in cLarge (cleared only by Step C.1)!
		applySingleFile(e, FileID(1), FileSnapshot{
			Terms:  []RawID{a, fa, ffa, gfa},
			Unions: []UnionPair{{A: ffa, B: gfa}},
		})
		applySingleFile(e, FileID(2), FileSnapshot{
			Terms:  []RawID{cheap},
			Unions: []UnionPair{{A: cheap, B: ffa}},
		})
		ext := NewExtractor(e, ExtractorConfig{Cost: AstSizeCost})
		defer ext.Close()
		if c, ok, err := ext.BestCost(ffa); err != nil || !ok || c != 1 {
			t.Fatalf("WITNESS_INCECLEAR_M04 init want 1, got (%d,%v,%v)", c, ok, err)
		}
		retractSingleFile(e, FileID(2))
		if err := ext.CheckInvariants(); err != nil {
			t.Fatalf("WITNESS_INCECLEAR_M04: stale domination flag survived cheap witness delete: %v", err)
		}
		c, ok, err := ext.BestCost(ffa)
		if err != nil || !ok || c != 3 {
			t.Fatalf("WITNESS_INCECLEAR_M04: want fallback cost 3, got (%d,%v,%v)", c, ok, err)
		}
	})
}
