package egglog

import (
	"fmt"
	"math/bits"
	"math/rand/v2"
	"reflect"
	"slices"
	"testing"
)

func assertTypeNoPointers(t *testing.T, typ reflect.Type) {
	t.Helper()
	switch typ.Kind() {
	case reflect.Pointer, reflect.UnsafePointer, reflect.Slice, reflect.Map,
		reflect.Chan, reflect.Func, reflect.Interface, reflect.String:
		t.Fatalf("noscan violation: %v has pointer-bearing kind %v", typ, typ.Kind())
	case reflect.Array:
		assertTypeNoPointers(t, typ.Elem())
	case reflect.Struct:
		for i := 0; i < typ.NumField(); i++ {
			assertTypeNoPointers(t, typ.Field(i).Type)
		}
	}
}

func TestGo127VNextNoscanStructuralInvariants(t *testing.T) {
	assertTypeNoPointers(t, reflect.TypeFor[lctNode]())
	assertTypeNoPointers(t, reflect.TypeFor[ettNode]())
	assertTypeNoPointers(t, reflect.TypeFor[ComponentHeader]())
	assertTypeNoPointers(t, reflect.TypeFor[edgeRec]())
	assertTypeNoPointers(t, reflect.TypeFor[sigBucket]())
	assertTypeNoPointers(t, reflect.TypeFor[dllNode]())
	assertTypeNoPointers(t, reflect.TypeFor[parentNode]())
	assertTypeNoPointers(t, reflect.TypeFor[opArgNode]())
	assertTypeNoPointers(t, reflect.TypeFor[derivRec]())
	assertTypeNoPointers(t, reflect.TypeFor[termUseNode]())
	assertTypeNoPointers(t, reflect.TypeFor[factUseNode]())
	assertTypeNoPointers(t, reflect.TypeFor[vFactNode]())
	assertTypeNoPointers(t, reflect.TypeFor[factMeta]())
	assertTypeNoPointers(t, reflect.TypeFor[quotFactNode]())
	assertTypeNoPointers(t, reflect.TypeFor[quotColNode]())
	assertTypeNoPointers(t, reflect.TypeFor[quotBucket]())
	assertTypeNoPointers(t, reflect.TypeFor[colListHead]())
	assertTypeNoPointers(t, reflect.TypeFor[relTagKey]())
	assertTypeNoPointers(t, reflect.TypeFor[relTagEntry]())
	assertTypeNoPointers(t, reflect.TypeFor[attrValSet]())
	assertTypeNoPointers(t, reflect.TypeFor[baseLatSet]())
	assertTypeNoPointers(t, reflect.TypeFor[ruleCompileInfo]())
	assertTypeNoPointers(t, reflect.TypeFor[opClassBucket]())
	assertTypeNoPointers(t, reflect.TypeFor[appTermKey]())
	assertTypeNoPointers(t, reflect.TypeFor[packedFactKey]())
	assertTypeNoPointers(t, reflect.TypeFor[sigKey]())
	assertTypeNoPointers(t, reflect.TypeFor[canonFactKey]())
	assertTypeNoPointers(t, reflect.TypeFor[relSliceKey]())
	assertTypeNoPointers(t, reflect.TypeFor[bitSpan]())
	assertTypeNoPointers(t, reflect.TypeFor[supportLink]())
	assertTypeNoPointers(t, reflect.TypeFor[costHeapEntry]())
}

func scalarBitsetAndToRef(dst, a, b []uint64) bool {
	var acc uint64
	for i := range dst {
		w := a[i] & b[i]
		dst[i] = w
		acc |= w
	}
	return acc != 0
}

func scalarBitsetPopCountRef(a []uint64) int {
	total := 0
	for _, w := range a {
		total += bits.OnesCount64(w)
	}
	return total
}

func TestGo127VNextBitsetSIMDKernelsParity(t *testing.T) {
	rng := rand.New(rand.NewPCG(20261216, 4099))
	for nWords := 1; nWords <= 20; nWords++ {
		a := make([]uint64, nWords)
		b := make([]uint64, nWords)
		d1 := make([]uint64, nWords)
		d2 := make([]uint64, nWords)
		for trial := 0; trial < 200; trial++ {
			for i := 0; i < nWords; i++ {
				switch trial % 4 {
				case 0:
					a[i] = 0
					b[i] = rng.Uint64()
				case 1:
					a[i] = rng.Uint64() & rng.Uint64() & rng.Uint64()
					b[i] = rng.Uint64() & rng.Uint64() & rng.Uint64()
				default:
					a[i] = rng.Uint64()
					b[i] = rng.Uint64()
				}
			}
			gotAny := bitsetAndTo(d1, a, b)
			wantAny := scalarBitsetAndToRef(d2, a, b)
			if gotAny != wantAny || !slices.Equal(d1, d2) {
				t.Fatalf("nWords=%d trial=%d bitsetAndTo mismatch: gotAny=%v wantAny=%v", nWords, trial, gotAny, wantAny)
			}

			copy(d1, a)
			gotIn := bitsetAndInPlace(d1, b)
			if gotIn != wantAny || !slices.Equal(d1, d2) {
				t.Fatalf("nWords=%d trial=%d bitsetAndInPlace mismatch: gotIn=%v wantAny=%v", nWords, trial, gotIn, wantAny)
			}

			if gotPop, wantPop := bitsetPopCount(a), scalarBitsetPopCountRef(a); gotPop != wantPop {
				t.Fatalf("nWords=%d trial=%d bitsetPopCount=%d want=%d", nWords, trial, gotPop, wantPop)
			}
		}
	}
}

func FuzzWCOJBitsetSIMDKernels(f *testing.F) {
	f.Add(uint8(1), []byte{1, 2, 3, 4, 5, 6, 7, 8})
	f.Add(uint8(8), []byte{0xff, 0, 0xaa, 0x55, 0x11, 0x22, 0x33, 0x44})
	f.Add(uint8(17), []byte{0xde, 0xad, 0xbe, 0xef, 0xca, 0xfe, 0xba, 0xbe})
	f.Fuzz(func(t *testing.T, rawWords uint8, data []byte) {
		nWords := int(rawWords%20) + 1
		a := make([]uint64, nWords)
		b := make([]uint64, nWords)
		for i := 0; i < len(data); i++ {
			w := (i / 8) % nWords
			shift := uint((i % 8) * 8)
			if (i/8)/nWords%2 == 0 {
				a[w] ^= uint64(data[i]) << shift
			} else {
				b[w] ^= uint64(data[i]) << shift
			}
		}
		d1 := make([]uint64, nWords)
		d2 := make([]uint64, nWords)
		gotAny := bitsetAndTo(d1, a, b)
		wantAny := scalarBitsetAndToRef(d2, a, b)
		if gotAny != wantAny || !slices.Equal(d1, d2) {
			t.Fatalf("bitsetAndTo mismatch (nWords=%d)", nWords)
		}
		copy(d1, a)
		if bitsetAndInPlace(d1, b) != wantAny || !slices.Equal(d1, d2) {
			t.Fatalf("bitsetAndInPlace mismatch (nWords=%d)", nWords)
		}
		if bitsetPopCount(a) != scalarBitsetPopCountRef(a) {
			t.Fatalf("bitsetPopCount mismatch (nWords=%d)", nWords)
		}
	})
}

// buildCyclicTriangleWorkload builds a skewed high-degree directed graph with N vertices
// (exercising multi-word AVX-512 ClassID bitsets) and cyclic 3-clique rule:
//
//	Edge(x, y) /\ Edge(y, z) /\ Edge(x, z) => Path(x, z)
func buildCyclicTriangleWorkload(nVerts int) (*Engine, []RawID, FileID, FileSnapshot, FileSnapshot) {
	const relTri RelID = 50
	e := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1})
	e.AddRule(Rule{
		Name: "cyclic_triangle_join",
		Body: []BodyAtom{
			{Kind: AtomRel, Rel: relEdge, Arity: 2, Vars: [5]uint8{0, 1}},
			{Kind: AtomRel, Rel: relEdge, Arity: 2, Vars: [5]uint8{1, 2}},
			{Kind: AtomRel, Rel: relEdge, Arity: 2, Vars: [5]uint8{0, 2}},
		},
		Actions: []HeadAction{
			{Kind: ActionFact, Rel: relTri, Arity: 2, Vars: [5]uint8{0, 2}},
		},
	})
	verts := make([]RawID, nVerts)
	for i := 0; i < nVerts; i++ {
		verts[i] = e.InternConst(opEntity, fmt.Sprintf("tv_%04d", i))
	}
	var baseFacts []FactKey
	// Create dense fan-out hubs (even nodes connect to many targets, odd nodes connect to disjoint targets)
	// plus sparse planted triangles so WCOJ bitset intersection prunes >95% of naive nested probes.
	hubCount := min(nVerts/4, 40)
	for h := 0; h < hubCount; h++ {
		// Hub h connects to ~120 high-index targets (even indices)
		for t := hubCount + (h % 2); t < nVerts; t += 4 {
			baseFacts = append(baseFacts, makeFact(relEdge, verts[h], verts[t]))
		}
		// Planted triangles: h -> mid -> target and h -> target for 2 targets
		mid := hubCount + h
		if mid+4 < nVerts {
			baseFacts = append(baseFacts,
				makeFact(relEdge, verts[h], verts[mid]),
				makeFact(relEdge, verts[mid], verts[mid+2]),
				makeFact(relEdge, verts[h], verts[mid+2]),
			)
		}
	}
	// Make mid nodes high out-degree too (connecting to odd targets that hubs mostly do NOT reach).
	for m := hubCount; m < hubCount*2 && m < nVerts; m++ {
		for t := hubCount*2 + 1; t < nVerts; t += 4 {
			baseFacts = append(baseFacts, makeFact(relEdge, verts[m], verts[t]))
		}
	}

	baseSnap := FileSnapshot{Terms: verts, Facts: baseFacts}
	toggleFID := FileID(2)
	var toggleFacts []FactKey
	for h := 0; h < min(12, hubCount); h++ {
		mid := hubCount + h
		if mid+3 < nVerts {
			toggleFacts = append(toggleFacts, makeFact(relEdge, verts[h], verts[mid+1]))
		}
	}
	toggleOn := FileSnapshot{Facts: toggleFacts}
	toggleOff := FileSnapshot{}
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{1: baseSnap, toggleFID: toggleOn})
	return e, verts, toggleFID, toggleOn, toggleOff
}

func TestGo127VNextCyclicTriangleAndDiamondWCOJParity(t *testing.T) {
	e, verts, fid, on, off := buildCyclicTriangleWorkload(160)
	if err := e.CheckInvariants(); err != nil {
		t.Fatalf("initial cyclic triangle invariants failed: %v", err)
	}
	// Verify exact quotient isomorphism against a fresh RebuildFromBase engine on retract + restore!
	_ = verts
	triRels := []RelID{relEdge, 50}
	for step := 0; step < 6; step++ {
		snap := off
		if step%2 == 1 {
			snap = on
		}
		e.ApplyFileEdits(nil, map[FileID]FileSnapshot{fid: snap})
		AssertRebuildParity(t, fmt.Sprintf("cyclic_triangle_step_%d", step), e, triRels)
	}

	// Diamond AtomTerm rule exercising wcojTermsByOpArg:
	//   Pair(0, 1, 2) /\ F(1, 3) /\ F(2, 3) => Union(1, 2)
	const opM OpID = 77
	e2 := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1})
	e2.AddRule(Rule{
		Name: "diamond_term_arg",
		Body: []BodyAtom{
			{Kind: AtomTerm, Op: opPair, Arity: 2, Vars: [5]uint8{0, 1, 2}},
			{Kind: AtomTerm, Op: opM, Arity: 2, Vars: [5]uint8{1, 3, 4}},
			{Kind: AtomTerm, Op: opM, Arity: 2, Vars: [5]uint8{2, 5, 4}},
		},
		Actions: []HeadAction{
			{Kind: ActionUnion, Vars: [5]uint8{1, 2}},
		},
	})
	var allTerms []RawID
	var f1Terms []RawID
	var f2Terms []RawID
	for i := 0; i < 40; i++ {
		x := e2.InternConst(opEntity, fmt.Sprintf("dx_%d", i))
		w1 := e2.InternConst(opEntity, fmt.Sprintf("dw1_%d", i))
		w2 := e2.InternConst(opEntity, fmt.Sprintf("dw2_%d", i))
		m1 := e2.InternApp(opM, w1, x)
		m2 := e2.InternApp(opM, w2, x)
		p := e2.InternApp(opPair, m1, m2)
		allTerms = append(allTerms, x, w1, w2, m1, m2, p)
		if i < 30 {
			f1Terms = append(f1Terms, x, w1, w2, m1, m2, p)
		} else {
			f2Terms = append(f2Terms, x, w1, w2, m1, m2, p)
		}
	}
	e2.ApplyFileEdits(nil, map[FileID]FileSnapshot{1: {Terms: f1Terms}, 2: {Terms: f2Terms}})
	if err := e2.CheckInvariants(); err != nil {
		t.Fatalf("diamond initial invariants: %v", err)
	}
	// Verify all 40 pairs unified their children (m1 == m2)
	for i := 0; i < 40; i++ {
		m1 := allTerms[i*6+3]
		m2 := allTerms[i*6+4]
		if !e2.Equivalent(m1, m2) {
			t.Fatalf("pair %d children %d and %d not unified by diamond_term_arg", i, m1, m2)
		}
	}
	// Retract file 2 and verify exact parity with RebuildFromBase.
	e2.ApplyFileEdits([]FileID{2}, nil)
	AssertRebuildParity(t, "diamond_term_arg_retract", e2, nil)
}

func BenchmarkGo127VNext_TierLLCTPeel1000(b *testing.B) {
	const classSize = 1000
	e := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1})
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
	last := FileID(classSize)
	leafOff := map[FileID]FileSnapshot{last: {Terms: []RawID{nodes[classSize-1], apps[classSize-1]}}}
	leafOn := map[FileID]FileSnapshot{last: {Terms: []RawID{nodes[classSize-1], apps[classSize-1]}, Unions: []UnionPair{{nodes[classSize-2], nodes[classSize-1]}}}}

	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		e.ApplyFileEdits(nil, leafOff)
		e.ApplyFileEdits(nil, leafOn)
	}
}

func BenchmarkGo127VNext_CyclicTriangleWCOJ(b *testing.B) {
	// 520 vertices => 9 uint64 words (>512 bits), engaging AVX-512 bitsetAndTo/bitsetAndInPlace.
	e, _, fid, on, off := buildCyclicTriangleWorkload(520)
	mapOff := map[FileID]FileSnapshot{fid: off}
	mapOn := map[FileID]FileSnapshot{fid: on}

	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		e.ApplyFileEdits(nil, mapOff)
		e.ApplyFileEdits(nil, mapOn)
	}
}

func BenchmarkGo127VNext_TermArgDiamondJoin(b *testing.B) {
	const opM OpID = 77
	const nPairs = 200
	e := NewEngine(Config{PromoteThreshold: 64, DemoteThreshold: 32, CircuitBreakerFrac: -1})
	e.AddRule(Rule{
		Name: "diamond_term_arg",
		Body: []BodyAtom{
			{Kind: AtomTerm, Op: opPair, Arity: 2, Vars: [5]uint8{0, 1, 2}},
			{Kind: AtomTerm, Op: opM, Arity: 2, Vars: [5]uint8{1, 3, 4}},
			{Kind: AtomTerm, Op: opM, Arity: 2, Vars: [5]uint8{2, 5, 4}},
		},
		Actions: []HeadAction{
			{Kind: ActionUnion, Vars: [5]uint8{1, 2}},
		},
	})
	var baseTerms []RawID
	var editOnTerms []RawID
	var editOffTerms []RawID
	for i := 0; i < nPairs; i++ {
		x := e.InternConst(opEntity, fmt.Sprintf("bx_%d", i))
		w1 := e.InternConst(opEntity, fmt.Sprintf("bw1_%d", i))
		w2 := e.InternConst(opEntity, fmt.Sprintf("bw2_%d", i))
		m1 := e.InternApp(opM, w1, x)
		m2 := e.InternApp(opM, w2, x)
		p := e.InternApp(opPair, m1, m2)
		if i < nPairs-10 {
			baseTerms = append(baseTerms, x, w1, w2, m1, m2, p)
		} else {
			editOnTerms = append(editOnTerms, x, w1, w2, m1, m2, p)
			editOffTerms = append(editOffTerms, x, w1, w2, m1, m2)
		}
	}
	e.ApplyFileEdits(nil, map[FileID]FileSnapshot{1: {Terms: baseTerms}, 2: {Terms: editOnTerms}})
	mapOff := map[FileID]FileSnapshot{2: {Terms: editOffTerms}}
	mapOn := map[FileID]FileSnapshot{2: {Terms: editOnTerms}}

	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		e.ApplyFileEdits(nil, mapOff)
		e.ApplyFileEdits(nil, mapOn)
	}
}

func BenchmarkGo127VNext_BitsetAndInPlace1024(b *testing.B) {
	const words = 16
	baseA := make([]uint64, words)
	src := make([]uint64, words)
	dst := make([]uint64, words)
	rng := rand.New(rand.NewPCG(77, 999))
	for i := range words {
		baseA[i] = rng.Uint64()
		src[i] = rng.Uint64()
	}
	hits := 0
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		copy(dst, baseA)
		if bitsetAndInPlace(dst, src) {
			hits++
		}
	}
	if hits == 0 {
		b.Fatal("impossible")
	}
}
