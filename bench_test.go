package egglog

import (
	"fmt"
	"testing"
)

// =============================================================================
// 5-Regime Head-to-Head Go Benchmark Suite:
//   FullRebuild vs. NaiveDRed+UFReset vs. DEC-EGGLOG (Tier-S / Tier-L / B/F)
// =============================================================================

// buildModularContractWorkload constructs an N-file realistic polyglot contract
// workspace (each file defines a DTO record, 3 fields, 1 wrapper alias, 1 cross-file
// contract equivalence to its module pair, and 2 lattice bits — ~10 terms/file).
type modularWorkload struct {
	nFiles int
	snaps  map[FileID]FileSnapshot
	alt    map[FileID]FileSnapshot // edited leaf variant for toggling
	rules  []Rule
}

func setupModularWorkload(e *Engine, nFiles int) modularWorkload {
	rules := []Rule{
		// Congruence on Field(rec, k) + SlotType(slot, t1) & SlotType(slot, t2) => union(t1, t2)
		{
			Name: "slot_type_unify",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relR, Arity: 2, Vars: [5]uint8{0, 1}},
				{Kind: AtomRel, Rel: relR, Arity: 2, Vars: [5]uint8{0, 2}},
			},
			Actions: []HeadAction{
				{Kind: ActionUnion, Vars: [5]uint8{1, 2}},
			},
		},
		// Transitive Calls -> HandlesContract propagation
		{
			Name: "trans_contract_base",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relEdge, Arity: 2, Vars: [5]uint8{0, 1}},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relPath, Arity: 2, Vars: [5]uint8{0, 1}},
			},
		},
		{
			Name: "trans_contract_step",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relPath, Arity: 2, Vars: [5]uint8{0, 1}},
				{Kind: AtomRel, Rel: relEdge, Arity: 2, Vars: [5]uint8{1, 2}},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relPath, Arity: 2, Vars: [5]uint8{0, 2}},
			},
		},
		// Conflict lattice lift + HasConflict
		{
			Name: "codec_conflict",
			Body: []BodyAtom{
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitInt},
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitStr},
			},
			Actions: []HeadAction{
				{Kind: ActionLat, Lat: latType, Vars: [5]uint8{0}, Bits: bitConflict},
			},
		},
		{
			Name: "record_hazard",
			Body: []BodyAtom{
				{Kind: AtomLatGuard, Lat: latType, Vars: [5]uint8{0}, Mask: bitConflict},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relHasConflict, Arity: 1, Vars: [5]uint8{0}},
			},
		},
	}
	for _, r := range rules {
		e.AddRule(r)
	}

	kID := e.InternConst(opEntity, "key:id")
	kName := e.InternConst(opEntity, "key:name")
	kPayload := e.InternConst(opEntity, "key:payload")

	snaps := make(map[FileID]FileSnapshot, nFiles)
	alt := make(map[FileID]FileSnapshot, nFiles)
	recs := make([]RawID, nFiles)
	for i := 0; i < nFiles; i++ {
		recs[i] = e.InternConst(opEntity, fmt.Sprintf("dto_%04d", i))
	}

	for i := 0; i < nFiles; i++ {
		fid := FileID(i + 1)
		r := recs[i]
		fID := e.InternApp(opPair, r, kID)
		fName := e.InternApp(opPair, r, kName)
		fPay := e.InternApp(opPair, r, kPayload)
		subDTO := e.InternConst(opEntity, fmt.Sprintf("sub_%04d", i))
		fnA := e.InternConst(opEntity, fmt.Sprintf("fnA_%04d", i))
		fnB := e.InternConst(opEntity, fmt.Sprintf("fnB_%04d", i))

		snap := FileSnapshot{
			Terms: []RawID{r, fID, fName, fPay, subDTO, fnA, fnB},
			Facts: []FactKey{
				makeFact(relR, fPay, subDTO),
				makeFact(relEdge, fnA, fnB),
			},
			Lattices: []LatticeContrib{
				{Lat: latType, Target: fID, Bits: bitInt},
				{Lat: latType, Target: fName, Bits: bitStr},
			},
		}
		// Pair even/odd files into 2-file cross-language DTO seams (plus 4-file clusters)
		if i%2 == 1 {
			snap.Unions = append(snap.Unions, UnionPair{recs[i-1], r})
		}
		if i%4 == 3 {
			prevB := e.InternConst(opEntity, fmt.Sprintf("fnB_%04d", i-1))
			snap.Facts = append(snap.Facts, makeFact(relEdge, prevB, fnA))
		}
		snaps[fid] = snap

		// Alternate edited snapshot: toggle fID type INT -> STR (creates & retracts conflict!) + drop/restore union
		altSnap := FileSnapshot{
			Terms: append([]RawID(nil), snap.Terms...),
			Facts: append([]FactKey(nil), snap.Facts...),
			Lattices: []LatticeContrib{
				{Lat: latType, Target: fID, Bits: bitStr},
				{Lat: latType, Target: fName, Bits: bitStr},
			},
		}
		alt[fid] = altSnap
	}
	e.ApplyFileEdits(nil, snaps)
	return modularWorkload{nFiles: nFiles, snaps: snaps, alt: alt, rules: rules}
}

// =============================================================================
// Regime 1: 1-File Body-Only No-Op Edit (Content-Anchored Diff Short-Circuit)
// =============================================================================

func BenchmarkDecEgglog_1_BodyOnlyNoOp(b *testing.B) {
	const nFiles = 300
	cfg := Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: 0.35}

	b.Run("FullRebuild_300Files", func(b *testing.B) {
		e := NewEngine(cfg)
		w := setupModularWorkload(e, nFiles)
		target := FileID(150)
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{target: w.snaps[target]})
			e.RebuildFromBase()
		}
	})

	b.Run("DecEgglog_300Files", func(b *testing.B) {
		e := NewEngine(cfg)
		w := setupModularWorkload(e, nFiles)
		target := FileID(150)
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{target: w.snaps[target]})
		}
		b.ReportMetric(float64(e.Stats().NoOpApplies)/float64(b.N), "noop/op")
	})
}

// =============================================================================
// Regime 2: Modular 1-File Leaf Contract Edit (N = 50, 300, 1500 Files)
//   Comparing FullRebuild vs. NaiveDRed+UFReset vs. DEC-EGGLOG
// =============================================================================

func BenchmarkDecEgglog_2_ModularLeafEdit(b *testing.B) {
	sizes := []int{50, 300, 1500}
	cfg := Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: 0.35}

	for _, nFiles := range sizes {
		b.Run(fmt.Sprintf("FullRebuild_%dFiles", nFiles), func(b *testing.B) {
			e := NewEngine(cfg)
			w := setupModularWorkload(e, nFiles)
			target := FileID(nFiles/2 + 1)
			if target%2 == 0 {
				target++ // pick an odd file with a cross-file union edge!
			}
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				snap := w.alt[target]
				if i%2 == 1 {
					snap = w.snaps[target]
				}
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{target: snap})
				e.RebuildFromBase()
			}
		})

		b.Run(fmt.Sprintf("NaiveDRedUFReset_%dFiles", nFiles), func(b *testing.B) {
			n := NewNaiveDRedUFReset(cfg)
			w := setupModularWorkload(n.eng, nFiles)
			target := FileID(nFiles/2 + 1)
			if target%2 == 0 {
				target++
			}
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				snap := w.alt[target]
				if i%2 == 1 {
					snap = w.snaps[target]
				}
				n.ApplyWithUFReset(nil, map[FileID]FileSnapshot{target: snap})
			}
		})

		b.Run(fmt.Sprintf("DecEgglog_%dFiles", nFiles), func(b *testing.B) {
			e := NewEngine(cfg)
			w := setupModularWorkload(e, nFiles)
			target := FileID(nFiles/2 + 1)
			if target%2 == 0 {
				target++
			}
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				snap := w.alt[target]
				if i%2 == 1 {
					snap = w.snaps[target]
				}
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{target: snap})
			}
			b.ReportMetric(float64(e.Stats().LastAffectedNodes), "aff_nodes")
		})
	}
}

// =============================================================================
// Regime 3: Coalesced Multi-File fswatch Edit Bursts (5-file & 20-file on 300 files)
// =============================================================================

func BenchmarkDecEgglog_3_CoalescedBurst(b *testing.B) {
	const nFiles = 300
	cfg := Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: 0.35}

	for _, burstSize := range []int{5, 20} {
		b.Run(fmt.Sprintf("FullRebuild_Burst%d", burstSize), func(b *testing.B) {
			e := NewEngine(cfg)
			w := setupModularWorkload(e, nFiles)
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				batch := make(map[FileID]FileSnapshot, burstSize)
				for j := 0; j < burstSize; j++ {
					fid := FileID(1 + ((i*burstSize + j*7) % nFiles))
					if i%2 == 0 {
						batch[fid] = w.alt[fid]
					} else {
						batch[fid] = w.snaps[fid]
					}
				}
				e.ApplyFileEdits(nil, batch)
				e.RebuildFromBase()
			}
		})

		b.Run(fmt.Sprintf("DecEgglog_Burst%d", burstSize), func(b *testing.B) {
			e := NewEngine(cfg)
			w := setupModularWorkload(e, nFiles)
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				batch := make(map[FileID]FileSnapshot, burstSize)
				for j := 0; j < burstSize; j++ {
					fid := FileID(1 + ((i*burstSize + j*7) % nFiles))
					if i%2 == 0 {
						batch[fid] = w.alt[fid]
					} else {
						batch[fid] = w.snaps[fid]
					}
				}
				e.ApplyFileEdits(nil, batch)
			}
		})
	}
}

// =============================================================================
// Regime 4: Giant-Class (|C| = 1000) Leaf Peel vs. Hub Fracture + Tier-L + Alpha Sweep
// =============================================================================

func BenchmarkDecEgglog_4_GiantClassAndAlphaSweep(b *testing.B) {
	const classSize = 1000

	buildGiantChain := func(cfg Config) (*Engine, []RawID, []RawID) {
		e := NewEngine(cfg)
		nodes := make([]RawID, classSize)
		apps := make([]RawID, classSize)
		for i := 0; i < classSize; i++ {
			nodes[i] = e.InternConst(opEntity, fmt.Sprintf("g%04d", i))
			apps[i] = e.InternApp(opF, nodes[i])
		}
		snaps := make(map[FileID]FileSnapshot, classSize)
		snaps[1] = FileSnapshot{Terms: []RawID{nodes[0], apps[0]}, Lattices: []LatticeContrib{{latType, nodes[0], bitInt}}}
		for i := 1; i < classSize; i++ {
			snaps[FileID(i+1)] = FileSnapshot{
				Terms:  []RawID{nodes[i], apps[i]},
				Unions: []UnionPair{{nodes[i-1], nodes[i]}},
			}
		}
		e.ApplyFileEdits(nil, snaps)
		return e, nodes, apps
	}

	// 4a. Leaf peel from giant |C|=1000 class (Tier-L O(log n) vs DisableTierL O(|C|) vs FullRebuild!)
	b.Run("LeafPeel_FullRebuild_1000", func(b *testing.B) {
		e, nodes, apps := buildGiantChain(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1})
		last := FileID(classSize)
		leafOff := FileSnapshot{Terms: []RawID{nodes[classSize-1], apps[classSize-1]}}
		leafOn := FileSnapshot{Terms: []RawID{nodes[classSize-1], apps[classSize-1]}, Unions: []UnionPair{{nodes[classSize-2], nodes[classSize-1]}}}
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if i%2 == 0 {
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{last: leafOff})
			} else {
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{last: leafOn})
			}
			e.RebuildFromBase()
		}
	})

	b.Run("LeafPeel_TierSOnly_1000", func(b *testing.B) {
		e, nodes, apps := buildGiantChain(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1, DisableTierL: true})
		last := FileID(classSize)
		leafOff := FileSnapshot{Terms: []RawID{nodes[classSize-1], apps[classSize-1]}}
		leafOn := FileSnapshot{Terms: []RawID{nodes[classSize-1], apps[classSize-1]}, Unions: []UnionPair{{nodes[classSize-2], nodes[classSize-1]}}}
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if i%2 == 0 {
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{last: leafOff})
			} else {
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{last: leafOn})
			}
		}
	})

	b.Run("LeafPeel_TierL_LCT_ETT_1000", func(b *testing.B) {
		e, nodes, apps := buildGiantChain(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1, DisableTierL: false})
		last := FileID(classSize)
		leafOff := FileSnapshot{Terms: []RawID{nodes[classSize-1], apps[classSize-1]}}
		leafOn := FileSnapshot{Terms: []RawID{nodes[classSize-1], apps[classSize-1]}, Unions: []UnionPair{{nodes[classSize-2], nodes[classSize-1]}}}
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if i%2 == 0 {
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{last: leafOff})
			} else {
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{last: leafOn})
			}
		}
		b.ReportMetric(float64(e.Stats().TierLPromotions), "tierL_prom")
	})

	// 4b. Hub fracture (50/50 giant split) with circuit-breaker alpha sweep!
	for _, alpha := range []float64{-1, 0.15, 0.25, 0.35, 0.50} {
		label := "HubFracture_CB_Off"
		if alpha > 0 {
			label = fmt.Sprintf("HubFracture_CB_%.2f", alpha)
		}
		b.Run(label, func(b *testing.B) {
			e, nodes, apps := buildGiantChain(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: alpha})
			mid := FileID(classSize/2 + 1)
			midOff := FileSnapshot{Terms: []RawID{nodes[classSize/2], apps[classSize/2]}}
			midOn := FileSnapshot{Terms: []RawID{nodes[classSize/2], apps[classSize/2]}, Unions: []UnionPair{{nodes[classSize/2-1], nodes[classSize/2]}}}
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				if i%2 == 0 {
					e.ApplyFileEdits(nil, map[FileID]FileSnapshot{mid: midOff})
				} else {
					e.ApplyFileEdits(nil, map[FileID]FileSnapshot{mid: midOn})
				}
			}
			b.ReportMetric(float64(e.Stats().CircuitBreakerRebuilds), "cb_rebuilds")
		})
	}
}

// =============================================================================
// Regime 5: Dense Cyclic Congruence+Rule Graph — FullProvenance vs SingleWitnessBF
// =============================================================================

func BenchmarkDecEgglog_5_DenseCyclicBFAblation(b *testing.B) {
	const clusters = 40
	const k = 6

	buildDenseCyclic := func(singleBF bool) (*Engine, FileID, FileSnapshot, FileSnapshot) {
		cfg := Config{
			PromoteThreshold:   64,
			DemoteThreshold:    32,
			CircuitBreakerFrac: -1,
			SingleWitnessBF:    singleBF,
		}
		e := NewEngine(cfg)
		for _, r := range standardAdversarialRules() {
			e.AddRule(r)
		}
		snaps := make(map[FileID]FileSnapshot, clusters*2)
		var targetFID FileID
		var targetOn, targetOff FileSnapshot

		for cl := 0; cl < clusters; cl++ {
			vs := make([]RawID, k)
			injs := make([]RawID, k)
			for j := 0; j < k; j++ {
				vs[j] = e.InternConst(opEntity, fmt.Sprintf("cl%d_v%d", cl, j))
				injs[j] = e.InternApp(opInj, vs[j])
			}
			// Base ring + chords creating dense cyclic congruence + injective rule derivations!
			var baseUnions []UnionPair
			for j := 0; j < k-1; j++ {
				baseUnions = append(baseUnions, UnionPair{vs[j], vs[j+1]})
			}
			baseUnions = append(baseUnions, UnionPair{vs[0], vs[k-1]})
			fidBase := FileID(cl*2 + 1)
			fidChord := FileID(cl*2 + 2)
			snaps[fidBase] = FileSnapshot{Terms: append(vs, injs...), Unions: baseUnions}
			chordOn := FileSnapshot{Unions: []UnionPair{{vs[0], vs[k/2]}}}
			snaps[fidChord] = chordOn
			if cl == clusters/2 {
				targetFID = fidChord
				targetOn = chordOn
				targetOff = FileSnapshot{}
			}
		}
		e.ApplyFileEdits(nil, snaps)
		return e, targetFID, targetOn, targetOff
	}

	b.Run("FullProvenance_DenseCyclic", func(b *testing.B) {
		e, fid, on, off := buildDenseCyclic(false)
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if i%2 == 0 {
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: off})
			} else {
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: on})
			}
		}
		b.ReportMetric(float64(e.Stats().NonTreeO1Deletes+e.Stats().ZeroCascadeSwaps)/float64(b.N), "fast_del/op")
	})

	b.Run("SingleWitnessBF_DenseCyclic", func(b *testing.B) {
		e, fid, on, off := buildDenseCyclic(true)
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			if i%2 == 0 {
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: off})
			} else {
				e.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: on})
			}
		}
		b.ReportMetric(float64(e.Stats().BFWitnessRepairs)/float64(b.N), "bf_repairs/op")
	})
}
