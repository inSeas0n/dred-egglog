package egglog

import (
	"fmt"
	"sort"
	"strings"
	"testing"
)

// =============================================================================
// Independent Ground-Truth From-Scratch Oracle (FullRebuildOracle)
// + NaiveDRedUFReset Benchmark Baseline
// + Representation-Independent Quotient-Isomorphism Fingerprinter
// =============================================================================

type oracleTermRec struct {
	key   TermKey
	depth uint32
}

// FullRebuildOracle is a completely independent, dead-simple monotonic
// from-scratch least-fixpoint solver for the full Rule DSL. It recomputes
// lfp(T_{P,E}) from scratch over surviving file snapshots on every Compute().
type FullRebuildOracle struct {
	rules        []Rule
	maxTermDepth uint32
	files        map[FileID]FileSnapshot

	// Structural term dictionary mirroring (or seeded from) the test's interned terms.
	terms    []oracleTermRec
	termToID map[TermKey]RawID
}

func NewFullRebuildOracle(maxTermDepth uint32, rules ...Rule) *FullRebuildOracle {
	o := &FullRebuildOracle{
		maxTermDepth: maxTermDepth,
		files:        make(map[FileID]FileSnapshot),
		termToID:     make(map[TermKey]RawID),
	}
	for _, r := range rules {
		o.rules = append(o.rules, r)
	}
	return o
}

func (o *FullRebuildOracle) SyncInternTable(e *Engine) {
	// Ensure oracle knows every TermKey ever interned in e up to e's live/known RawIDs.
	for id := RawID(0); ; id++ {
		tk, ok := e.TermOf(id)
		if !ok {
			break
		}
		o.ensureTermKey(id, tk)
	}
}

func (o *FullRebuildOracle) ensureTermKey(id RawID, tk TermKey) {
	for int(id) >= len(o.terms) {
		o.terms = append(o.terms, oracleTermRec{})
	}
	var depth uint32
	if tk.Arity > 0 {
		var maxChild uint32
		for i := uint8(0); i < tk.Arity; i++ {
			c := tk.Children[i]
			if int(c) < len(o.terms) && o.terms[c].depth > maxChild {
				maxChild = o.terms[c].depth
			}
		}
		depth = maxChild + 1
	}
	o.terms[id] = oracleTermRec{key: tk, depth: depth}
	o.termToID[tk] = id
}

func (o *FullRebuildOracle) internTermKey(tk TermKey) RawID {
	if id, ok := o.termToID[tk]; ok {
		return id
	}
	id := RawID(len(o.terms))
	o.ensureTermKey(id, tk)
	return id
}

func (o *FullRebuildOracle) ApplyFileEdits(removed []FileID, updated map[FileID]FileSnapshot) {
	for _, fid := range removed {
		delete(o.files, fid)
	}
	for fid, snap := range updated {
		// Copy slices so caller mutation cannot alias oracle state.
		cp := FileSnapshot{
			Terms:    append([]RawID(nil), snap.Terms...),
			Unions:   append([]UnionPair(nil), snap.Unions...),
			Facts:    append([]FactKey(nil), snap.Facts...),
			Lattices: append([]LatticeContrib(nil), snap.Lattices...),
			Attrs:    append([]NodeAttr(nil), snap.Attrs...),
		}
		o.files[fid] = cp
	}
}

func (o *FullRebuildOracle) termDesc(id RawID, memo map[RawID]string) string {
	if s, ok := memo[id]; ok {
		return s
	}
	tk := o.terms[id].key
	var s string
	if tk.Arity == 0 {
		s = fmt.Sprintf("c%d(%q)", tk.Op, tk.ConstKey)
	} else {
		parts := make([]string, tk.Arity)
		for i := uint8(0); i < tk.Arity; i++ {
			parts[i] = o.termDesc(tk.Children[i], memo)
		}
		s = fmt.Sprintf("f%d(%s)", tk.Op, strings.Join(parts, ","))
	}
	memo[id] = s
	return s
}

func termDescFromEngine(e *Engine, id RawID, memo map[RawID]string) string {
	if s, ok := memo[id]; ok {
		return s
	}
	tk, ok := e.TermOf(id)
	if !ok {
		return fmt.Sprintf("<missing:%d>", id)
	}
	var s string
	if tk.Arity == 0 {
		s = fmt.Sprintf("c%d(%q)", tk.Op, tk.ConstKey)
	} else {
		parts := make([]string, tk.Arity)
		for i := uint8(0); i < tk.Arity; i++ {
			parts[i] = termDescFromEngine(e, tk.Children[i], memo)
		}
		s = fmt.Sprintf("f%d(%s)", tk.Op, strings.Join(parts, ","))
	}
	memo[id] = s
	return s
}

// StateFingerprint is a representation-independent canonical fingerprint of an
// egglog state: exact surviving term set, exact quotient partition, exact
// canonicalized Datalog facts, and exact per-term lattice values.
type StateFingerprint struct {
	LiveTerms  []string
	Partition  []string // each class formatted as sorted comma-joined TermDescs
	CanonFacts []string // sorted "rel:tag(classRep0,...)"
	Lattices   []string // sorted "termDesc:lat=0x..." for non-zero lattice values
}

func (f StateFingerprint) Diff(other StateFingerprint) string {
	var b strings.Builder
	if !equalStringSlices(f.LiveTerms, other.LiveTerms) {
		fmt.Fprintf(&b, "\n  LiveTerms mismatch:\n    want: %v\n    got : %v", f.LiveTerms, other.LiveTerms)
	}
	if !equalStringSlices(f.Partition, other.Partition) {
		fmt.Fprintf(&b, "\n  Partition mismatch:\n    want: %v\n    got : %v", f.Partition, other.Partition)
	}
	if !equalStringSlices(f.CanonFacts, other.CanonFacts) {
		fmt.Fprintf(&b, "\n  CanonFacts mismatch:\n    want: %v\n    got : %v", f.CanonFacts, other.CanonFacts)
	}
	if !equalStringSlices(f.Lattices, other.Lattices) {
		fmt.Fprintf(&b, "\n  Lattices mismatch:\n    want: %v\n    got : %v", f.Lattices, other.Lattices)
	}
	return b.String()
}

func equalStringSlices(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// Compute computes the exact ground-truth StateFingerprint from scratch.
func (o *FullRebuildOracle) Compute(e *Engine, rels []RelID) StateFingerprint {
	o.SyncInternTable(e)

	liveSet := make(map[RawID]bool)
	var addWithSubterms func(id RawID)
	addWithSubterms = func(id RawID) {
		if liveSet[id] {
			return
		}
		liveSet[id] = true
		tk := o.terms[id].key
		for i := uint8(0); i < tk.Arity; i++ {
			addWithSubterms(tk.Children[i])
		}
	}

	var baseUnions []UnionPair
	var baseFacts []FactKey
	baseLats := make(map[RawID][MaxLattices]uint64)
	attrs := make(map[uint64]uint32) // (uint64(term)<<8)|uint64(key) -> val

	// Deterministic iteration over active files
	fids := make([]FileID, 0, len(o.files))
	for fid := range o.files {
		fids = append(fids, fid)
	}
	sort.Slice(fids, func(i, j int) bool { return fids[i] < fids[j] })

	for _, fid := range fids {
		snap := o.files[fid]
		for _, t := range snap.Terms {
			addWithSubterms(t)
		}
		for _, u := range snap.Unions {
			addWithSubterms(u.A)
			addWithSubterms(u.B)
			baseUnions = append(baseUnions, u)
		}
		for _, fk := range snap.Facts {
			for i := uint8(0); i < fk.Arity; i++ {
				addWithSubterms(fk.Args[i])
			}
			baseFacts = append(baseFacts, fk)
		}
		for _, lc := range snap.Lattices {
			addWithSubterms(lc.Target)
			cur := baseLats[lc.Target]
			cur[lc.Lat] |= lc.Bits
			baseLats[lc.Target] = cur
		}
		for _, na := range snap.Attrs {
			addWithSubterms(na.Term)
			attrs[(uint64(na.Term)<<8)|uint64(na.Key)] = na.Val
		}
	}

	// Simple union-find over liveSet
	parent := make(map[RawID]RawID, len(liveSet))
	classLat := make(map[RawID][MaxLattices]uint64, len(liveSet))
	for id := range liveSet {
		parent[id] = id
		classLat[id] = baseLats[id]
	}
	var find func(RawID) RawID
	find = func(x RawID) RawID {
		for parent[x] != x {
			parent[x] = parent[parent[x]]
			x = parent[x]
		}
		return x
	}
	union := func(a, b RawID) bool {
		ra, rb := find(a), find(b)
		if ra == rb {
			return false
		}
		if ra > rb {
			ra, rb = rb, ra
		}
		parent[rb] = ra
		la, lb := classLat[ra], classLat[rb]
		for l := 0; l < MaxLattices; l++ {
			la[l] |= lb[l]
		}
		classLat[ra] = la
		return true
	}

	for _, u := range baseUnions {
		union(u.A, u.B)
	}

	// Canonical fact set keyed by canonicalized FactKey
	canonFact := func(fk FactKey) FactKey {
		out := fk
		for i := uint8(0); i < out.Arity; i++ {
			out.Args[i] = find(out.Args[i])
		}
		return out
	}

	facts := make(map[FactKey]bool, len(baseFacts))
	for _, fk := range baseFacts {
		facts[canonFact(fk)] = true
	}

	// Monotone fixpoint loop
	changed := true
	for changed {
		changed = false

		// 1. Re-canonicalize facts
		newFacts := make(map[FactKey]bool, len(facts))
		for fk := range facts {
			newFacts[canonFact(fk)] = true
		}
		facts = newFacts

		// 2. Congruence closure over all live App terms
		type hcKey struct {
			op    OpID
			arity uint8
			args  [MaxTermArity]RawID
		}
		hc := make(map[hcKey]RawID)
		liveList := make([]RawID, 0, len(liveSet))
		for id := range liveSet {
			liveList = append(liveList, id)
		}
		sort.Slice(liveList, func(i, j int) bool { return liveList[i] < liveList[j] })

		for _, id := range liveList {
			tk := o.terms[id].key
			if tk.Arity == 0 {
				continue
			}
			var k hcKey
			k.op = tk.Op
			k.arity = tk.Arity
			for i := uint8(0); i < tk.Arity; i++ {
				k.args[i] = find(tk.Children[i])
			}
			if prev, ok := hc[k]; ok {
				if union(prev, id) {
					changed = true
				}
			} else {
				hc[k] = id
			}
		}

		// Collect current canonical representatives and live members per class
		classMembers := make(map[RawID][]RawID)
		for _, id := range liveList {
			r := find(id)
			classMembers[r] = append(classMembers[r], id)
		}
		reps := make([]RawID, 0, len(classMembers))
		for r := range classMembers {
			reps = append(reps, r)
		}
		sort.Slice(reps, func(i, j int) bool { return reps[i] < reps[j] })

		// Build fact slices per RelID for backtracking evaluation
		factsByRel := make(map[RelID][]FactKey)
		for fk := range facts {
			factsByRel[fk.Rel] = append(factsByRel[fk.Rel], fk)
		}
		// Build App terms per OpID
		appsByOp := make(map[OpID][]RawID)
		for _, id := range liveList {
			tk := o.terms[id].key
			if tk.Arity > 0 {
				appsByOp[tk.Op] = append(appsByOp[tk.Op], id)
			}
		}

		// 3. Evaluate all rules
		for _, rule := range o.rules {
			var env [16]RawID
			var bound [16]bool

			// Helper: does class r contain any member with attr(key)==val?
			// Note: in our semantics, immutable attributes belong to syntactic terms;
			// in an e-class, we check concrete member bindings when AtomAttr* is tested.
			var evalBody func(idx int)
			evalBody = func(idx int) {
				if idx == len(rule.Body) {
					// Execute all head actions!
					for _, act := range rule.Actions {
						switch act.Kind {
						case ActionUnion:
							a, b := env[act.Vars[0]], env[act.Vars[1]]
							if union(a, b) {
								changed = true
							}
						case ActionFact:
							var fk FactKey
							fk.Rel = act.Rel
							fk.Arity = act.Arity
							fk.Tag = act.Tag
							for i := uint8(0); i < act.Arity; i++ {
								fk.Args[i] = find(env[act.Vars[i]])
							}
							if !facts[fk] {
								facts[fk] = true
								changed = true
							}
						case ActionLat:
							targetRep := find(env[act.Vars[0]])
							bits := act.Bits
							if act.LatTransfer != nil {
								srcRep := find(env[act.SrcVar])
								bits |= act.LatTransfer(classLat[srcRep][act.SrcLat])
							}
							cur := classLat[targetRep]
							if (cur[act.Lat] | bits) != cur[act.Lat] {
								cur[act.Lat] |= bits
								classLat[targetRep] = cur
								changed = true
							}
						case ActionSkolem:
							if o.maxTermDepth == 0 {
								continue
							}
							var tk TermKey
							tk.Op = act.Op
							tk.Arity = act.Arity
							var maxD uint32
							for i := uint8(0); i < act.Arity; i++ {
								c := find(env[act.Vars[i+1]])
								// Compute min structural depth across class c!
								minD := ^uint32(0)
								var bestC RawID = c
								for _, m := range classMembers[c] {
									if o.terms[m].depth < minD {
										minD = o.terms[m].depth
										bestC = m
									}
								}
								tk.Children[i] = bestC
								if minD > maxD {
									maxD = minD
								}
							}
							if maxD+1 > o.maxTermDepth {
								continue
							}
							sid := o.internTermKey(tk)
							if !liveSet[sid] {
								liveSet[sid] = true
								parent[sid] = sid
								classLat[sid] = baseLats[sid]
								changed = true
							}
							env[act.Vars[0]] = find(sid)
							bound[act.Vars[0]] = true
						}
					}
					return
				}

				atom := rule.Body[idx]
				switch atom.Kind {
				case AtomRel:
					for _, fk := range factsByRel[atom.Rel] {
						if fk.Arity != atom.Arity {
							continue
						}
						if atom.MatchTag && fk.Tag != atom.Tag {
							continue
						}
						savedEnv, savedBound := env, bound
						ok := true
						for i := uint8(0); i < atom.Arity; i++ {
							v := atom.Vars[i]
							argRep := find(fk.Args[i])
							if bound[v] {
								if find(env[v]) != argRep {
									ok = false
									break
								}
							} else {
								env[v] = argRep
								bound[v] = true
							}
						}
						if ok {
							evalBody(idx + 1)
						}
						env, bound = savedEnv, savedBound
					}

				case AtomTerm:
					for _, tid := range appsByOp[atom.Op] {
						tk := o.terms[tid].key
						if tk.Arity != atom.Arity {
							continue
						}
						savedEnv, savedBound := env, bound
						ok := true
						v0 := atom.Vars[0]
						tRep := find(tid)
						if bound[v0] {
							if find(env[v0]) != tRep {
								ok = false
							}
						} else {
							env[v0] = tRep
							bound[v0] = true
						}
						for i := uint8(0); ok && i < atom.Arity; i++ {
							vi := atom.Vars[i+1]
							cRep := find(tk.Children[i])
							if bound[vi] {
								if find(env[vi]) != cRep {
									ok = false
									break
								}
							} else {
								env[vi] = cRep
								bound[vi] = true
							}
						}
						if ok {
							evalBody(idx + 1)
						}
						env, bound = savedEnv, savedBound
					}

				case AtomEq:
					v0, v1 := atom.Vars[0], atom.Vars[1]
					if bound[v0] && bound[v1] {
						if find(env[v0]) == find(env[v1]) {
							evalBody(idx + 1)
						}
					} else if bound[v0] {
						savedEnv, savedBound := env, bound
						env[v1] = find(env[v0])
						bound[v1] = true
						evalBody(idx + 1)
						env, bound = savedEnv, savedBound
					} else if bound[v1] {
						savedEnv, savedBound := env, bound
						env[v0] = find(env[v1])
						bound[v0] = true
						evalBody(idx + 1)
						env, bound = savedEnv, savedBound
					} else {
						for _, r := range reps {
							savedEnv, savedBound := env, bound
							env[v0], env[v1] = r, r
							bound[v0], bound[v1] = true, true
							evalBody(idx + 1)
							env, bound = savedEnv, savedBound
						}
					}

				case AtomLatGuard:
					v0 := atom.Vars[0]
					if bound[v0] {
						r := find(env[v0])
						if (classLat[r][atom.Lat] & atom.Mask) == atom.Mask {
							evalBody(idx + 1)
						}
					} else {
						for _, r := range reps {
							if (classLat[r][atom.Lat] & atom.Mask) == atom.Mask {
								savedEnv, savedBound := env, bound
								env[v0] = r
								bound[v0] = true
								evalBody(idx + 1)
								env, bound = savedEnv, savedBound
							}
						}
					}

				case AtomAttrEq:
					v0 := atom.Vars[0]
					checkRep := func(r RawID) bool {
						for _, m := range classMembers[r] {
							if val, ok := attrs[(uint64(m)<<8)|uint64(atom.AttrKey)]; ok && val == atom.AttrVal {
								return true
							}
						}
						return false
					}
					if bound[v0] {
						if checkRep(find(env[v0])) {
							evalBody(idx + 1)
						}
					} else {
						for _, r := range reps {
							if checkRep(r) {
								savedEnv, savedBound := env, bound
								env[v0] = r
								bound[v0] = true
								evalBody(idx + 1)
								env, bound = savedEnv, savedBound
							}
						}
					}

				case AtomAttrNotEq:
					v0, v1 := atom.Vars[0], atom.Vars[1]
					r0, r1 := find(env[v0]), find(env[v1])
					// True if there exist concrete members m0 in r0, m1 in r1 with distinct attr values
					matched := false
					for _, m0 := range classMembers[r0] {
						val0, ok0 := attrs[(uint64(m0)<<8)|uint64(atom.AttrKey)]
						if !ok0 {
							continue
						}
						for _, m1 := range classMembers[r1] {
							val1, ok1 := attrs[(uint64(m1)<<8)|uint64(atom.AttrKey)]
							if ok1 && val0 != val1 {
								matched = true
								break
							}
						}
						if matched {
							break
						}
					}
					if matched {
						evalBody(idx + 1)
					}
				}
			}

			evalBody(0)
		}
	}

	// Build canonical representation-independent fingerprint!
	memo := make(map[RawID]string, len(liveSet))
	liveDescs := make([]string, 0, len(liveSet))
	classes := make(map[RawID][]string)
	for id := range liveSet {
		d := o.termDesc(id, memo)
		liveDescs = append(liveDescs, d)
		r := find(id)
		classes[r] = append(classes[r], d)
	}
	sort.Strings(liveDescs)

	repToCanon := make(map[RawID]string, len(classes))
	partition := make([]string, 0, len(classes))
	for r, members := range classes {
		sort.Strings(members)
		repToCanon[r] = members[0]
		partition = append(partition, "{"+strings.Join(members, ",")+"}")
	}
	sort.Strings(partition)

	relFilter := make(map[RelID]bool, len(rels))
	for _, r := range rels {
		relFilter[r] = true
	}
	factSet := make(map[string]bool)
	for fk := range facts {
		if len(relFilter) > 0 && !relFilter[fk.Rel] {
			continue
		}
		args := make([]string, fk.Arity)
		allLive := true
		for i := uint8(0); i < fk.Arity; i++ {
			a := fk.Args[i]
			if !liveSet[a] {
				allLive = false
				break
			}
			args[i] = repToCanon[find(a)]
		}
		if !allLive {
			continue
		}
		s := fmt.Sprintf("r%d:%d(%s)", fk.Rel, fk.Tag, strings.Join(args, ","))
		factSet[s] = true
	}
	canonFacts := make([]string, 0, len(factSet))
	for s := range factSet {
		canonFacts = append(canonFacts, s)
	}
	sort.Strings(canonFacts)

	var lats []string
	for id := range liveSet {
		r := find(id)
		d := memo[id]
		for l := 0; l < MaxLattices; l++ {
			if v := classLat[r][l]; v != 0 {
				lats = append(lats, fmt.Sprintf("%s:L%d=0x%x", d, l, v))
			}
		}
	}
	sort.Strings(lats)

	return StateFingerprint{
		LiveTerms:  liveDescs,
		Partition:  partition,
		CanonFacts: canonFacts,
		Lattices:   lats,
	}
}

// EngineFingerprint computes the exact same representation-independent canonical
// fingerprint from a live decremental Engine, and also asserts HasFact parity!
func EngineFingerprint(t testing.TB, e *Engine, rels []RelID) StateFingerprint {
	t.Helper()
	live := e.LiveTerms()
	memo := make(map[RawID]string, len(live))
	liveDescs := make([]string, 0, len(live))
	classes := make(map[ClassID][]string)
	for _, id := range live {
		if !e.IsActiveTerm(id) {
			t.Fatalf("LiveTerms() returned inactive term %d", id)
		}
		d := termDescFromEngine(e, id, memo)
		liveDescs = append(liveDescs, d)
		c := e.Find(id)
		if c == InvalidClass {
			t.Fatalf("live term %d (%s) has InvalidClass", id, d)
		}
		classes[c] = append(classes[c], d)
	}
	sort.Strings(liveDescs)

	classToCanon := make(map[ClassID]string, len(classes))
	partition := make([]string, 0, len(classes))
	for c, members := range classes {
		sort.Strings(members)
		classToCanon[c] = members[0]
		partition = append(partition, "{"+strings.Join(members, ",")+"}")
		// Also verify ClassSize / ClassMembers consistency!
		if sz := e.ClassSize(c); sz != len(members) {
			t.Fatalf("ClassSize(%d) = %d, want %d (members=%v)", c, sz, len(members), members)
		}
		if cm := e.ClassMembers(c); len(cm) != len(members) {
			t.Fatalf("len(ClassMembers(%d)) = %d, want %d", c, len(cm), len(members))
		}
	}
	sort.Strings(partition)

	factSet := make(map[string]bool)
	for _, rel := range rels {
		for _, fk := range e.QueryFacts(rel) {
			if !e.HasFact(fk) {
				t.Fatalf("QueryFacts(%d) returned %+v but HasFact returned false", rel, fk)
			}
			args := make([]string, fk.Arity)
			for i := uint8(0); i < fk.Arity; i++ {
				c := e.Find(fk.Args[i])
				if c == InvalidClass {
					t.Fatalf("QueryFacts(%d) returned fact with dead arg %d", rel, fk.Args[i])
				}
				args[i] = classToCanon[c]
			}
			s := fmt.Sprintf("r%d:%d(%s)", fk.Rel, fk.Tag, strings.Join(args, ","))
			factSet[s] = true
		}
	}
	canonFacts := make([]string, 0, len(factSet))
	for s := range factSet {
		canonFacts = append(canonFacts, s)
	}
	sort.Strings(canonFacts)

	var lats []string
	for _, id := range live {
		d := memo[id]
		for l := LatID(0); l < MaxLattices; l++ {
			if v := e.LatticeValue(l, id); v != 0 {
				lats = append(lats, fmt.Sprintf("%s:L%d=0x%x", d, l, v))
			}
		}
	}
	sort.Strings(lats)

	return StateFingerprint{
		LiveTerms:  liveDescs,
		Partition:  partition,
		CanonFacts: canonFacts,
		Lattices:   lats,
	}
}

// AssertQuotientIsomorphic verifies 100% Quotient-Isomorphism between live Engine
// and FullRebuildOracle AND runs Engine.CheckInvariants().
func AssertQuotientIsomorphic(t testing.TB, label string, e *Engine, oracle *FullRebuildOracle, rels []RelID) {
	t.Helper()
	if err := e.CheckInvariants(); err != nil {
		t.Fatalf("[%s] CheckInvariants() failed: %v", label, err)
	}
	want := oracle.Compute(e, rels)
	got := EngineFingerprint(t, e, rels)
	if diff := want.Diff(got); diff != "" {
		t.Fatalf("[%s] Quotient-Isomorphism VIOLATED:%s", label, diff)
	}
}

// AssertRebuildParity verifies that live Engine state matches Engine.RebuildFromBase()
// on a cloned snapshot (critical for F1 Skolem congruence verification too!).
func AssertRebuildParity(t testing.TB, label string, e *Engine, rels []RelID) {
	t.Helper()
	if err := e.CheckInvariants(); err != nil {
		t.Fatalf("[%s] CheckInvariants() before rebuild failed: %v", label, err)
	}
	before := EngineFingerprint(t, e, rels)
	e.RebuildFromBase()
	if err := e.CheckInvariants(); err != nil {
		t.Fatalf("[%s] CheckInvariants() after rebuild failed: %v", label, err)
	}
	after := EngineFingerprint(t, e, rels)
	if diff := after.Diff(before); diff != "" {
		t.Fatalf("[%s] RebuildFromBase() parity VIOLATED (want=rebuilt, got=incremental):%s", label, diff)
	}
}

// VerifyProofChain checks that Explain(a, b) returns a well-formed, acyclic,
// strictly rank-valid chain connecting a to b.
func VerifyProofChain(t testing.TB, e *Engine, a, b RawID) {
	t.Helper()
	if !e.Equivalent(a, b) {
		steps, ok := e.Explain(a, b)
		if ok || len(steps) != 0 {
			t.Fatalf("Explain(%d, %d) returned ok=%v len=%d for non-equivalent nodes", a, b, ok, len(steps))
		}
		return
	}
	steps, ok := e.Explain(a, b)
	if !ok {
		t.Fatalf("Explain(%d, %d) returned ok=false for equivalent nodes", a, b)
	}
	if a == b {
		return
	}
	if len(steps) == 0 {
		t.Fatalf("Explain(%d, %d) returned empty proof for distinct equivalent nodes", a, b)
	}
	if steps[0].From != a {
		t.Fatalf("Explain(%d, %d) starts at %d, want %d", a, b, steps[0].From, a)
	}
	cur := a
	var checkSteps func(chain []ProofStep, maxRank uint32, depth int)
	checkSteps = func(chain []ProofStep, maxRank uint32, depth int) {
		if depth > 64 {
			t.Fatalf("Explain(%d, %d) proof tree exceeded depth 64 (possible cycle!)", a, b)
		}
		for i, st := range chain {
			if st.Rank >= maxRank {
				t.Fatalf("Explain(%d, %d) subproof rank %d >= parent rank %d (acyclicity violated!)", a, b, st.Rank, maxRank)
			}
			if i > 0 && st.From != chain[i-1].To {
				t.Fatalf("Explain(%d, %d) disconnected step %d: prev.To=%d != step.From=%d", a, b, i, chain[i-1].To, st.From)
			}
			if !e.Equivalent(st.From, st.To) {
				t.Fatalf("Explain(%d, %d) step %d connects non-equivalent (%d, %d)", a, b, i, st.From, st.To)
			}
			for _, sub := range st.SubProofs {
				if len(sub) > 0 {
					checkSteps(sub, st.Rank, depth+1)
				}
			}
		}
	}
	for i, st := range steps {
		if st.From != cur {
			t.Fatalf("Explain(%d, %d) step %d discontinuous: cur=%d != From=%d", a, b, i, cur, st.From)
		}
		cur = st.To
		for _, sub := range st.SubProofs {
			if len(sub) > 0 {
				checkSteps(sub, st.Rank, 1)
			}
		}
	}
	if cur != b {
		t.Fatalf("Explain(%d, %d) ended at %d, want %d", a, b, cur, b)
	}
}

// =============================================================================
// NaiveDRedUFReset Baseline (for Head-to-Head Go Benchmarks)
// Maintains per-file EDB incrementally, but resets Union-Find + derived tables
// via RebuildFromBase() on any non-empty deletion.
// =============================================================================

type NaiveDRedUFReset struct {
	eng *Engine
}

func NewNaiveDRedUFReset(cfg Config, rules ...Rule) *NaiveDRedUFReset {
	cfg.CircuitBreakerFrac = 0 // Force immediate rebuild whenever any deletion occurs!
	e := NewEngine(cfg)
	for _, r := range rules {
		e.AddRule(r)
	}
	return &NaiveDRedUFReset{eng: e}
}

func (n *NaiveDRedUFReset) ApplyWithUFReset(removed []FileID, updated map[FileID]FileSnapshot) {
	// For pure monotonic adds with no removals/modifications, incremental insert runs;
	// on any removal or update of an existing file, resets UF & re-saturates from surviving EDB.
	n.eng.ApplyFileEdits(removed, updated)
	if len(removed) > 0 || len(updated) > 0 {
		n.eng.RebuildFromBase()
	}
}
