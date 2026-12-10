package egglog

import (
	"fmt"
	"math/rand"
	"testing"
)

// =============================================================================
// 1. Native Go `testing.F` Differential Fuzzer (Quotient-Isomorphism Oracle)
// =============================================================================

func FuzzDecrementalEgglogParity(f *testing.F) {
	// Rich deterministic seed corpus exercising deletes, bursts, cycles, lattices, and tier transitions.
	f.Add([]byte{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16})
	f.Add([]byte{0xff, 0x00, 0xaa, 0x55, 0x11, 0x22, 0x33, 0x44, 0x88, 0x99, 0xfe, 0x01})
	f.Add([]byte{7, 7, 7, 7, 250, 251, 252, 253, 3, 2, 1, 0, 99, 88, 77, 66, 55, 44, 33, 22})
	f.Add([]byte{42, 13, 91, 204, 17, 63, 129, 255, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100})

	rules := standardAdversarialRules()

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) < 4 {
			return
		}
		// Derive engine mode from first byte so fuzzing explores FullProv, SingleWitnessBF, and Tier-L!
		cfg := Config{
			PromoteThreshold:   4 + int(data[0]&0x07), // 4..11 to stress Tier-S <-> Tier-L constantly!
			DemoteThreshold:    2 + int(data[0]&0x03), // 2..5
			CircuitBreakerFrac: -1,
			SingleWitnessBF:    (data[0] & 0x08) != 0,
		}
		if cfg.DemoteThreshold >= cfg.PromoteThreshold {
			cfg.DemoteThreshold = cfg.PromoteThreshold / 2
		}

		e := NewEngine(cfg)
		for _, r := range rules {
			e.AddRule(r)
		}
		oracle := NewFullRebuildOracle(0, rules...)

		// Pre-intern a rich finite pool of ground syntactic terms (depth 0..2, unary + binary)
		const nConst = 8
		consts := make([]RawID, nConst)
		for i := 0; i < nConst; i++ {
			consts[i] = e.InternConst(opEntity, fmt.Sprintf("c%d", i))
		}
		pool := make([]RawID, 0, 48)
		pool = append(pool, consts...)
		for i := 0; i < 5; i++ {
			pool = append(pool,
				e.InternApp(opF, consts[i]),
				e.InternApp(opG, consts[i]),
				e.InternApp(opInj, consts[i]),
				e.InternApp(opWrap, consts[i]),
			)
		}
		for i := 0; i < 4; i++ {
			for j := 0; j < 4; j++ {
				pool = append(pool, e.InternApp(opPair, consts[i], consts[j]))
			}
		}
		// Depth-2 terms for cascading congruence + cyclic wrap/inj interactions
		pool = append(pool,
			e.InternApp(opF, e.InternApp(opF, consts[0])),
			e.InternApp(opF, e.InternApp(opF, consts[1])),
			e.InternApp(opInj, e.InternApp(opWrap, consts[0])),
			e.InternApp(opInj, e.InternApp(opWrap, consts[1])),
		)

		pos := 1
		nextByte := func() byte {
			if pos >= len(data) {
				return 0
			}
			b := data[pos]
			pos++
			return b
		}

		latBits := []LatticeContrib{
			{Lat: latType, Bits: bitInt},
			{Lat: latType, Bits: bitStr},
			{Lat: latType, Bits: bitBool},
			{Lat: latSev, Bits: bitSevLow},
			{Lat: latSev, Bits: bitSevHigh},
		}

		const maxFiles = 10
		step := 0
		for pos < len(data) && step < 48 {
			step++
			burst := 1 + int(nextByte()%3)
			var removed []FileID
			updated := make(map[FileID]FileSnapshot)

			for b := 0; b < burst && pos < len(data); b++ {
				fid := FileID(1 + nextByte()%maxFiles)
				act := nextByte() % 10
				if act < 3 {
					delete(updated, fid)
					removed = append(removed, fid)
					continue
				}
				var snap FileSnapshot
				nT := int(nextByte() % 4)
				for i := 0; i < nT && pos < len(data); i++ {
					snap.Terms = append(snap.Terms, pool[int(nextByte())%len(pool)])
				}
				nU := int(nextByte() % 3)
				for i := 0; i < nU && pos+1 < len(data); i++ {
					u := pool[int(nextByte())%len(pool)]
					v := pool[int(nextByte())%len(pool)]
					snap.Unions = append(snap.Unions, UnionPair{u, v})
				}
				nF := int(nextByte() % 3)
				for i := 0; i < nF && pos+2 < len(data); i++ {
					kind := nextByte() % 6
					x := pool[int(nextByte())%len(pool)]
					y := pool[int(nextByte())%len(pool)]
					switch kind {
					case 0:
						snap.Facts = append(snap.Facts, makeFact(relEdge, x, y))
					case 1:
						snap.Facts = append(snap.Facts, makeFact(relSameWire, x, y))
					case 2:
						snap.Facts = append(snap.Facts, makeFact(relSink, consts[int(x)%nConst]))
					case 3:
						snap.Facts = append(snap.Facts, makeFact(relR, x, y))
					case 4:
						snap.Facts = append(snap.Facts, makeFact(relS, x, y))
					case 5:
						snap.Facts = append(snap.Facts, makeFact(relT, x, y))
					}
				}
				nL := int(nextByte() % 3)
				for i := 0; i < nL && pos+1 < len(data); i++ {
					lc := latBits[int(nextByte())%len(latBits)]
					lc.Target = pool[int(nextByte())%len(pool)]
					snap.Lattices = append(snap.Lattices, lc)
				}
				updated[fid] = snap
			}

			e.ApplyFileEdits(removed, updated)
			oracle.ApplyFileEdits(removed, updated)
			AssertQuotientIsomorphic(t, fmt.Sprintf("fuzz_step_%d", step), e, oracle, allAdvRels)

			// Spot-check Explain proof validity on two live terms
			live := e.LiveTerms()
			if len(live) >= 2 {
				VerifyProofChain(t, e, live[0], live[len(live)-1])
			}
		}
	})
}

// =============================================================================
// 2. 10,000-Step Multi-Seed Randomized Metamorphic Differential Fuzzer
//    (2,500 steps x 4 configs = 10,000 verified steps + Permutation Confluence!)
// =============================================================================

func TestMetamorphic_10000Step_DifferentialFuzzer(t *testing.T) {
	configs := []struct {
		name  string
		seed  int64
		steps int
		cfg   Config
	}{
		{
			name:  "FullProv_TierSL",
			seed:  2026120801,
			steps: 2500,
			cfg:   Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1},
		},
		{
			name:  "SingleWitnessBF_TierSL",
			seed:  2026120802,
			steps: 2500,
			cfg:   Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1, SingleWitnessBF: true},
		},
		{
			name:  "FullProv_AggressiveTierL_Hysteresis",
			seed:  2026120803,
			steps: 2500,
			cfg:   Config{PromoteThreshold: 6, DemoteThreshold: 3, CircuitBreakerFrac: -1},
		},
		{
			name:  "SingleWitnessBF_AggressiveTierL_Hysteresis",
			seed:  2026120804,
			steps: 2500,
			cfg:   Config{PromoteThreshold: 6, DemoteThreshold: 3, CircuitBreakerFrac: 0.45, SingleWitnessBF: true},
		},
	}

	rules := standardAdversarialRules()

	for _, tc := range configs {
		t.Run(tc.name, func(t *testing.T) {
			rng := rand.New(rand.NewSource(tc.seed))
			e := NewEngine(tc.cfg)
			for _, r := range rules {
				e.AddRule(r)
			}
			oracle := NewFullRebuildOracle(0, rules...)

			const nConst = 10
			consts := make([]RawID, nConst)
			for i := 0; i < nConst; i++ {
				consts[i] = e.InternConst(opEntity, fmt.Sprintf("c%d", i))
			}
			pool := make([]RawID, 0, 64)
			pool = append(pool, consts...)
			for i := 0; i < 6; i++ {
				pool = append(pool,
					e.InternApp(opF, consts[i]),
					e.InternApp(opG, consts[i]),
					e.InternApp(opInj, consts[i]),
					e.InternApp(opWrap, consts[i]),
				)
			}
			for i := 0; i < 4; i++ {
				for j := 0; j < 4; j++ {
					pool = append(pool, e.InternApp(opPair, consts[i], consts[j]))
				}
			}
			for i := 0; i < 3; i++ {
				pool = append(pool,
					e.InternApp(opF, e.InternApp(opF, consts[i])),
					e.InternApp(opInj, e.InternApp(opWrap, consts[i])),
				)
			}

			latChoices := []LatticeContrib{
				{Lat: latType, Bits: bitInt},
				{Lat: latType, Bits: bitStr},
				{Lat: latType, Bits: bitBool},
				{Lat: latSev, Bits: bitSevLow},
				{Lat: latSev, Bits: bitSevHigh},
			}

			const nFiles = 18
			activeSnaps := make(map[FileID]FileSnapshot)

			randSnap := func() FileSnapshot {
				var s FileSnapshot
				nt := 1 + rng.Intn(4)
				for i := 0; i < nt; i++ {
					s.Terms = append(s.Terms, pool[rng.Intn(len(pool))])
				}
				nu := rng.Intn(3)
				for i := 0; i < nu; i++ {
					s.Unions = append(s.Unions, UnionPair{pool[rng.Intn(len(pool))], pool[rng.Intn(len(pool))]})
				}
				nf := rng.Intn(3)
				for i := 0; i < nf; i++ {
					x := pool[rng.Intn(len(pool))]
					y := pool[rng.Intn(len(pool))]
					switch rng.Intn(6) {
					case 0:
						s.Facts = append(s.Facts, makeFact(relEdge, x, y))
					case 1:
						s.Facts = append(s.Facts, makeFact(relSameWire, x, y))
					case 2:
						s.Facts = append(s.Facts, makeFact(relSink, consts[rng.Intn(3)]))
					case 3:
						s.Facts = append(s.Facts, makeFact(relR, x, y))
					case 4:
						s.Facts = append(s.Facts, makeFact(relS, x, y))
					case 5:
						s.Facts = append(s.Facts, makeFact(relT, x, y))
					}
				}
				nl := rng.Intn(3)
				for i := 0; i < nl; i++ {
					lc := latChoices[rng.Intn(len(latChoices))]
					lc.Target = pool[rng.Intn(len(pool))]
					s.Lattices = append(s.Lattices, lc)
				}
				return s
			}

			for step := 0; step < tc.steps; step++ {
				burst := 1
				if r := rng.Intn(100); r >= 65 && r < 85 {
					burst = 2
				} else if r >= 85 && r < 95 {
					burst = 3
				} else if r >= 95 {
					burst = 4
				}

				perm := rng.Perm(nFiles)
				var removed []FileID
				updated := make(map[FileID]FileSnapshot)
				for i := 0; i < burst; i++ {
					fid := FileID(perm[i] + 1)
					p := rng.Intn(100)
					if p < 35 {
						removed = append(removed, fid)
						delete(activeSnaps, fid)
					} else if p < 45 {
						if prev, ok := activeSnaps[fid]; ok {
							// Exact body-only no-op edit!
							updated[fid] = prev
							continue
						}
						sn := randSnap()
						updated[fid] = sn
						activeSnaps[fid] = sn
					} else {
						sn := randSnap()
						updated[fid] = sn
						activeSnaps[fid] = sn
					}
				}

				e.ApplyFileEdits(removed, updated)
				oracle.ApplyFileEdits(removed, updated)

				// Every single step MUST be 100% Quotient-Isomorphic AND pass CheckInvariants!
				AssertQuotientIsomorphic(t, fmt.Sprintf("%s/step_%d", tc.name, step), e, oracle, allAdvRels)

				// Periodically validate Explain proofs
				if step%50 == 0 {
					live := e.LiveTerms()
					if len(live) >= 2 {
						a := live[rng.Intn(len(live))]
						b := live[rng.Intn(len(live))]
						VerifyProofChain(t, e, a, b)
					}
				}
			}

			// Arbitrary Permutation Confluence Check (10 random insert/delete/re-insert permutations!)
			finalWant := oracle.Compute(e, allAdvRels)
			fids := make([]FileID, 0, len(activeSnaps))
			for fid := range activeSnaps {
				fids = append(fids, fid)
			}
			for trial := 0; trial < 10; trial++ {
				e2 := NewEngine(tc.cfg)
				for _, r := range rules {
					e2.AddRule(r)
				}
				// Re-intern the exact same pool in e2 so RawIDs align!
				for id := RawID(0); ; id++ {
					tk, ok := e.TermOf(id)
					if !ok {
						break
					}
					if tk.Arity == 0 {
						e2.InternConst(tk.Op, tk.ConstKey)
					} else {
						e2.InternApp(tk.Op, tk.Children[:tk.Arity]...)
					}
				}
				// Insert in shuffled order
				p1 := rng.Perm(len(fids))
				for _, idx := range p1 {
					fid := fids[idx]
					e2.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: activeSnaps[fid]})
				}
				got1 := EngineFingerprint(t, e2, allAdvRels)
				if diff := finalWant.Diff(got1); diff != "" {
					t.Fatalf("permutation insert confluence trial %d diverged:%s", trial, diff)
				}
				// Delete half in random order, then re-insert in another random order!
				p2 := rng.Perm(len(fids))
				half := p2[:len(p2)/2]
				for _, idx := range half {
					e2.ApplyFileEdits([]FileID{fids[idx]}, nil)
				}
				rng.Shuffle(len(half), func(i, j int) { half[i], half[j] = half[j], half[i] })
				for _, idx := range half {
					fid := fids[idx]
					e2.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: activeSnaps[fid]})
				}
				if err := e2.CheckInvariants(); err != nil {
					t.Fatalf("permutation trial %d CheckInvariants failed: %v", trial, err)
				}
				got2 := EngineFingerprint(t, e2, allAdvRels)
				if diff := finalWant.Diff(got2); diff != "" {
					t.Fatalf("permutation delete+reinsert confluence trial %d diverged:%s", trial, diff)
				}
			}

			st := e.Stats()
			t.Logf("%s: %d/2500 steps 100%% Quotient-Isomorphic + 10/10 permutation trials | merges=%d splits=%d o1_del=%d zero_casc=%d msf_evict=%d tierL_prom=%d tierL_dem=%d noop=%d",
				tc.name, tc.steps, st.Merges, st.Splits, st.NonTreeO1Deletes, st.ZeroCascadeSwaps,
				st.MSFEvictions, st.TierLPromotions, st.TierLDemotions, st.NoOpApplies)
		})
	}
}

// =============================================================================
// 3. F1 Skolem Generative Fragment 500-Step Metamorphic Rebuild-Parity Fuzzer
// =============================================================================

func TestMetamorphic_F1_Skolem_RebuildParity(t *testing.T) {
	rules := []Rule{
		{
			Name: "skolem_gen",
			Body: []BodyAtom{
				{Kind: AtomRel, Rel: relSeed, Arity: 1, Vars: [5]uint8{0}},
			},
			Actions: []HeadAction{
				{Kind: ActionSkolem, Op: opSkol, Arity: 1, Vars: [5]uint8{1, 0}},
				{Kind: ActionFact, Rel: relEdge, Arity: 2, Vars: [5]uint8{0, 1}},
			},
		},
		{
			Name: "skolem_feedback",
			Body: []BodyAtom{
				{Kind: AtomTerm, Op: opSkol, Arity: 1, Vars: [5]uint8{0, 1}},
				{Kind: AtomTerm, Op: opSkol, Arity: 1, Vars: [5]uint8{0, 2}},
				{Kind: AtomRel, Rel: relR, Arity: 1, Vars: [5]uint8{2}},
			},
			Actions: []HeadAction{
				{Kind: ActionFact, Rel: relSeed, Arity: 1, Vars: [5]uint8{1}},
			},
		},
	}

	rng := rand.New(rand.NewSource(2026120899))
	cfg := Config{PromoteThreshold: 6, DemoteThreshold: 3, CircuitBreakerFrac: -1, MaxTermDepth: 2}
	e := NewEngine(cfg)
	for _, r := range rules {
		e.AddRule(r)
	}
	consts := make([]RawID, 6)
	for i := range consts {
		consts[i] = e.InternConst(opEntity, fmt.Sprintf("s%d", i))
	}
	baseSk := []RawID{e.InternApp(opSkol, consts[0]), e.InternApp(opSkol, consts[1])}
	pool := append(append([]RawID(nil), consts...), baseSk...)

	const nFiles = 10
	rels := []RelID{relSeed, relEdge, relR}
	for step := 0; step < 500; step++ {
		fid := FileID(1 + rng.Intn(nFiles))
		if rng.Intn(100) < 35 {
			e.ApplyFileEdits([]FileID{fid}, nil)
		} else {
			var snap FileSnapshot
			for i := 0; i < 2; i++ {
				snap.Terms = append(snap.Terms, pool[rng.Intn(len(pool))])
			}
			if rng.Intn(2) == 0 {
				snap.Unions = append(snap.Unions, UnionPair{consts[rng.Intn(len(consts))], consts[rng.Intn(len(consts))]})
			}
			if rng.Intn(2) == 0 {
				snap.Facts = append(snap.Facts, makeFact(relSeed, consts[rng.Intn(len(consts))]))
			}
			if rng.Intn(3) == 0 {
				snap.Facts = append(snap.Facts, makeFact(relR, consts[rng.Intn(len(consts))]))
			}
			e.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: snap})
		}
		// Every 5 steps verify exact incremental vs RebuildFromBase parity + CheckInvariants!
		if err := e.CheckInvariants(); err != nil {
			t.Fatalf("F1 step %d CheckInvariants failed: %v", step, err)
		}
		if step%5 == 0 {
			// Compare against a fresh Engine loaded with same state via AssertRebuildParity on a copy?
			// Calling AssertRebuildParity checks incremental == rebuilt and continues from rebuilt;
			// so do it every 10 steps so we test long incremental chains in between!
			if step%10 == 0 {
				AssertRebuildParity(t, fmt.Sprintf("f1_step_%d", step), e, rels)
			}
		}
	}
}
