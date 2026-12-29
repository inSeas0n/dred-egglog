package egglog

import (
	"slices"
	"sort"
)

// SlotPair maps source slot Src to destination slot Dst in a finite-support slot permutation.
type SlotPair struct {
	Src uint32
	Dst uint32
}

// SlotPerm is a finite-support permutation over slot IDs (any unlisted slot is fixed).
type SlotPerm []SlotPair

// ApplyPerm applies finite-support slot permutation p to slot s.
func ApplyPerm(p SlotPerm, s uint32) uint32 {
	for _, kv := range p {
		if kv.Src == s {
			return kv.Dst
		}
	}
	return s
}

// PermInv returns the inverse slot permutation by swapping each (Src, Dst) entry.
func PermInv(p SlotPerm) SlotPerm {
	if len(p) == 0 {
		return nil
	}
	out := make(SlotPerm, len(p))
	for i, kv := range p {
		out[i] = SlotPair{Src: kv.Dst, Dst: kv.Src}
	}
	return out
}

// PermComp computes composition p1 ∘ p2 such that ApplyPerm(PermComp(p1, p2), s) == ApplyPerm(p1, ApplyPerm(p2, s)).
func PermComp(p1, p2 SlotPerm) SlotPerm {
	out := make(SlotPerm, 0, len(p1)+len(p2))
	for _, kv := range p2 {
		out = append(out, SlotPair{Src: kv.Src, Dst: ApplyPerm(p1, kv.Dst)})
	}
	for _, kv := range p1 {
		seen := false
		for _, kv2 := range p2 {
			if kv2.Src == kv.Src {
				seen = true
				break
			}
		}
		if !seen {
			out = append(out, kv)
		}
	}
	return out
}

// IsBijection returns true iff p has duplicate-free keys, duplicate-free values, and identical domain and image.
func IsBijection(p SlotPerm) bool {
	n := len(p)
	if n == 0 {
		return true
	}
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			if p[i].Src == p[j].Src || p[i].Dst == p[j].Dst {
				return false
			}
		}
	}
	for i := 0; i < n; i++ {
		foundVal := false
		for j := 0; j < n; j++ {
			if p[j].Dst == p[i].Src {
				foundVal = true
				break
			}
		}
		if !foundVal {
			return false
		}
	}
	return true
}

// CanonPerm computes the canonical minimal sorted representation of p (moved points sorted ascending).
func CanonPerm(p SlotPerm) SlotPerm {
	if len(p) == 0 {
		return nil
	}
	keys := make([]uint32, 0, len(p))
	for _, kv := range p {
		if !slices.Contains(keys, kv.Src) {
			keys = append(keys, kv.Src)
		}
	}
	slices.Sort(keys)
	out := make(SlotPerm, 0, len(keys))
	for _, k := range keys {
		v := ApplyPerm(p, k)
		if v != k {
			out = append(out, SlotPair{Src: k, Dst: v})
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// CmpPerm compares two canonical slot permutations lexicographically (matching Lean cmpPerm).
func CmpPerm(a, b SlotPerm) int {
	n := len(a)
	if len(b) < n {
		n = len(b)
	}
	for i := 0; i < n; i++ {
		if a[i].Src < b[i].Src {
			return -1
		}
		if a[i].Src > b[i].Src {
			return 1
		}
		if a[i].Dst < b[i].Dst {
			return -1
		}
		if a[i].Dst > b[i].Dst {
			return 1
		}
	}
	if len(a) < len(b) {
		return -1
	}
	if len(a) > len(b) {
		return 1
	}
	return 0
}

// EqualPerm returns true iff two canonical slot permutations are structurally identical.
func EqualPerm(a, b SlotPerm) bool {
	return CmpPerm(a, b) == 0
}

// SlottedTermKind identifies the constructor of a SlottedTerm.
type SlottedTermKind uint8

const (
	SlotKindSlot  SlottedTermKind = 0
	SlotKindConst SlottedTermKind = 1
	SlotKindUnary SlottedTermKind = 2
	SlotKindApp   SlottedTermKind = 3
	SlotKindBind  SlottedTermKind = 4
)

// SlottedTerm mirrors Spec.SlottedDRedSpec.SlottedTerm (non-nested AST with explicit binders).
type SlottedTerm struct {
	Kind   SlottedTermKind
	Slot   uint32
	Tag    uint32
	Op     uint32
	Binder uint32
	Arg    *SlottedTerm
	LHS    *SlottedTerm
	RHS    *SlottedTerm
	Body   *SlottedTerm
}

// MkSlot constructs a free/bound slot variable leaf.
func MkSlot(s uint32) SlottedTerm { return SlottedTerm{Kind: SlotKindSlot, Slot: s} }

// MkConst constructs an opaque constant leaf.
func MkConst(tag uint32) SlottedTerm { return SlottedTerm{Kind: SlotKindConst, Tag: tag} }

// MkUnary constructs a unary operator term.
func MkUnary(op uint32, arg SlottedTerm) SlottedTerm {
	a := arg
	return SlottedTerm{Kind: SlotKindUnary, Op: op, Arg: &a}
}

// MkApp constructs a binary application term.
func MkApp(op uint32, lhs, rhs SlottedTerm) SlottedTerm {
	l, r := lhs, rhs
	return SlottedTerm{Kind: SlotKindApp, Op: op, LHS: &l, RHS: &r}
}

// MkBind constructs a slot-binding term (λ binder. body).
func MkBind(binder uint32, body SlottedTerm) SlottedTerm {
	b := body
	return SlottedTerm{Kind: SlotKindBind, Binder: binder, Body: &b}
}

// ApplyPermToTerm applies permutation p equivariantly to all slot variables and binders.
func ApplyPermToTerm(p SlotPerm, t SlottedTerm) SlottedTerm {
	switch t.Kind {
	case SlotKindSlot:
		return MkSlot(ApplyPerm(p, t.Slot))
	case SlotKindConst:
		return t
	case SlotKindUnary:
		return MkUnary(t.Op, ApplyPermToTerm(p, *t.Arg))
	case SlotKindApp:
		return MkApp(t.Op, ApplyPermToTerm(p, *t.LHS), ApplyPermToTerm(p, *t.RHS))
	case SlotKindBind:
		return MkBind(ApplyPerm(p, t.Binder), ApplyPermToTerm(p, *t.Body))
	default:
		return t
	}
}

func rawFreeSlots(t SlottedTerm, dst []uint32) []uint32 {
	switch t.Kind {
	case SlotKindSlot:
		return append(dst, t.Slot)
	case SlotKindConst:
		return dst
	case SlotKindUnary:
		return rawFreeSlots(*t.Arg, dst)
	case SlotKindApp:
		dst = rawFreeSlots(*t.LHS, dst)
		return rawFreeSlots(*t.RHS, dst)
	case SlotKindBind:
		start := len(dst)
		dst = rawFreeSlots(*t.Body, dst)
		w := start
		for i := start; i < len(dst); i++ {
			if dst[i] != t.Binder {
				dst[w] = dst[i]
				w++
			}
		}
		return dst[:w]
	default:
		return dst
	}
}

func maxSlotInTerm(t SlottedTerm, cur uint32) uint32 {
	switch t.Kind {
	case SlotKindSlot:
		if t.Slot > cur {
			return t.Slot
		}
		return cur
	case SlotKindConst:
		return cur
	case SlotKindUnary:
		return maxSlotInTerm(*t.Arg, cur)
	case SlotKindApp:
		cur = maxSlotInTerm(*t.LHS, cur)
		return maxSlotInTerm(*t.RHS, cur)
	case SlotKindBind:
		if t.Binder > cur {
			cur = t.Binder
		}
		return maxSlotInTerm(*t.Body, cur)
	default:
		return cur
	}
}

func sortUniqueUint32(xs []uint32) []uint32 {
	if len(xs) == 0 {
		return []uint32{}
	}
	slices.Sort(xs)
	w := 1
	for i := 1; i < len(xs); i++ {
		if xs[i] != xs[w-1] {
			xs[w] = xs[i]
			w++
		}
	}
	return xs[:w]
}

// EffSupport returns the canonical sorted duplicate-free list of free slots in t.
func EffSupport(t SlottedTerm) []uint32 {
	raw := rawFreeSlots(t, nil)
	return sortUniqueUint32(raw)
}

// ReplaceSlot replaces sOld with sNew across xs and returns a canonical sorted unique slice.
func ReplaceSlot(xs []uint32, sOld, sNew uint32) []uint32 {
	if len(xs) == 0 {
		return []uint32{}
	}
	out := make([]uint32, len(xs))
	for i, s := range xs {
		if s == sOld {
			out[i] = sNew
		} else {
			out[i] = s
		}
	}
	return sortUniqueUint32(out)
}

func renameUnder(sOld, sNew uint32, env SlotPerm, nextFresh uint32, t SlottedTerm) SlottedTerm {
	switch t.Kind {
	case SlotKindSlot:
		return MkSlot(ApplyPerm(env, t.Slot))
	case SlotKindConst:
		return t
	case SlotKindUnary:
		return MkUnary(t.Op, renameUnder(sOld, sNew, env, nextFresh, *t.Arg))
	case SlotKindApp:
		return MkApp(
			t.Op,
			renameUnder(sOld, sNew, env, nextFresh, *t.LHS),
			renameUnder(sOld, sNew, env, nextFresh, *t.RHS),
		)
	case SlotKindBind:
		b := t.Binder
		if b == sOld {
			env2 := append(SlotPerm{{Src: b, Dst: b}}, env...)
			return MkBind(b, renameUnder(sOld, sNew, env2, nextFresh, *t.Body))
		}
		if b == sNew {
			// MUTANT_ANCHOR_M03_ALPHA_CAPTURE: binder freshness alpha-refresh guard
			env2 := append(SlotPerm{{Src: b, Dst: nextFresh}}, env...)
			return MkBind(nextFresh, renameUnder(sOld, sNew, env2, nextFresh+1, *t.Body))
		}
		env2 := append(SlotPerm{{Src: b, Dst: b}}, env...)
		return MkBind(b, renameUnder(sOld, sNew, env2, nextFresh, *t.Body))
	default:
		return t
	}
}

// RenameSlot performs capture-avoiding free-slot alpha-renaming sOld ↦ sNew
// (matching Spec.SlottedDRedSpec.renameSlot bit-exact).
func RenameSlot(t SlottedTerm, sOld, sNew uint32) SlottedTerm {
	if sOld == sNew {
		return t
	}
	m := sOld
	if sNew > m {
		m = sNew
	}
	m = maxSlotInTerm(t, m)
	base := m + 1
	return renameUnder(sOld, sNew, SlotPerm{{Src: sOld, Dst: sNew}}, base, t)
}

// CmpTerm compares two SlottedTerms under the strict total lexicographic order
// matching Spec.SlottedDRedSpec.cmpTerm bit-exact.
func CmpTerm(a, b SlottedTerm) int {
	if a.Kind < b.Kind {
		return -1
	}
	if a.Kind > b.Kind {
		return 1
	}
	switch a.Kind {
	case SlotKindSlot:
		if a.Slot < b.Slot {
			return -1
		}
		if a.Slot > b.Slot {
			return 1
		}
		return 0
	case SlotKindConst:
		if a.Tag < b.Tag {
			return -1
		}
		if a.Tag > b.Tag {
			return 1
		}
		return 0
	case SlotKindUnary:
		if a.Op < b.Op {
			return -1
		}
		if a.Op > b.Op {
			return 1
		}
		return CmpTerm(*a.Arg, *b.Arg)
	case SlotKindApp:
		if a.Op < b.Op {
			return -1
		}
		if a.Op > b.Op {
			return 1
		}
		if c := CmpTerm(*a.LHS, *b.LHS); c != 0 {
			return c
		}
		return CmpTerm(*a.RHS, *b.RHS)
	case SlotKindBind:
		if a.Binder < b.Binder {
			return -1
		}
		if a.Binder > b.Binder {
			return 1
		}
		return CmpTerm(*a.Body, *b.Body)
	default:
		return 0
	}
}

// EqualTerm returns true iff two SlottedTerms are structurally identical.
func EqualTerm(a, b SlottedTerm) bool {
	return CmpTerm(a, b) == 0
}

// HashTerm computes a deterministic 64-bit FNV-1a structural hash of a SlottedTerm.
func HashTerm(t SlottedTerm) uint64 {
	const (
		offset64 = uint64(14695981039346656037)
		prime64  = uint64(1099511628211)
	)
	var mix func(h uint64, v uint64) uint64
	mix = func(h uint64, v uint64) uint64 {
		h ^= v
		h *= prime64
		return h
	}
	var walk func(h uint64, cur SlottedTerm) uint64
	walk = func(h uint64, cur SlottedTerm) uint64 {
		h = mix(h, uint64(cur.Kind)+1)
		switch cur.Kind {
		case SlotKindSlot:
			return mix(h, uint64(cur.Slot))
		case SlotKindConst:
			return mix(h, uint64(cur.Tag))
		case SlotKindUnary:
			h = mix(h, uint64(cur.Op))
			return walk(h, *cur.Arg)
		case SlotKindApp:
			h = mix(h, uint64(cur.Op))
			h = walk(h, *cur.LHS)
			return walk(h, *cur.RHS)
		case SlotKindBind:
			h = mix(h, uint64(cur.Binder))
			return walk(h, *cur.Body)
		default:
			return h
		}
	}
	return walk(offset64, t)
}

// SymEdge is a provenance-tagged symmetry generator edge attached to e-class ClassID.
type SymEdge struct {
	EdgeID  uint32
	Epoch   uint32
	ClassID uint32
	Perm    SlotPerm
}

// SlotOp is a speculative symmetry edge insertion operation.
type SlotOp struct {
	EdgeID  uint32
	ClassID uint32
	Perm    SlotPerm
}

// SlottedEGraph maintains per-class finite slot-symmetry subgroups incrementally
// under edge insertion, DRed edge deletion, and optimistic speculative rollback.
type SlottedEGraph struct {
	baseEpoch     uint32
	curEpoch      uint32
	classEdges    map[uint32][]SymEdge
	edgeToClasses map[uint32][]uint32
	classSyms     map[uint32][]SlotPerm
	specTouched   map[uint32]struct{}
}

// NewSlottedEGraph creates an empty well-formed slotted e-graph at epoch 0.
func NewSlottedEGraph() *SlottedEGraph {
	return &SlottedEGraph{
		classEdges:    make(map[uint32][]SymEdge),
		edgeToClasses: make(map[uint32][]uint32),
		classSyms:     make(map[uint32][]SlotPerm),
		specTouched:   make(map[uint32]struct{}),
	}
}

// Clone deep-copies a SlottedEGraph.
func (g *SlottedEGraph) Clone() *SlottedEGraph {
	out := &SlottedEGraph{
		baseEpoch:     g.baseEpoch,
		curEpoch:      g.curEpoch,
		classEdges:    make(map[uint32][]SymEdge, len(g.classEdges)),
		edgeToClasses: make(map[uint32][]uint32, len(g.edgeToClasses)),
		classSyms:     make(map[uint32][]SlotPerm, len(g.classSyms)),
		specTouched:   make(map[uint32]struct{}, len(g.specTouched)),
	}
	for cid, es := range g.classEdges {
		cp := make([]SymEdge, len(es))
		copy(cp, es)
		out.classEdges[cid] = cp
	}
	for eid, cids := range g.edgeToClasses {
		cp := make([]uint32, len(cids))
		copy(cp, cids)
		out.edgeToClasses[eid] = cp
	}
	for cid, syms := range g.classSyms {
		cp := make([]SlotPerm, len(syms))
		copy(cp, syms)
		out.classSyms[cid] = cp
	}
	for cid := range g.specTouched {
		out.specTouched[cid] = struct{}{}
	}
	return out
}

func subgroupCap(numSlots int) int {
	switch numSlots {
	case 0, 1:
		return 1
	case 2:
		return 2
	case 3:
		return 6
	case 4:
		return 24
	default:
		return 120
	}
}

func insertSortedPerm(xs []SlotPerm, p SlotPerm) ([]SlotPerm, bool) {
	idx, found := slices.BinarySearchFunc(xs, p, CmpPerm)
	if found {
		return xs, false
	}
	xs = append(xs, nil)
	copy(xs[idx+1:], xs[idx:])
	xs[idx] = p
	return xs, true
}

// ComputeClassSubgroup computes the canonical sorted finite symmetry subgroup generated
// by bijective edges (matching Spec.SlottedDRedSpec.computeClassSubgroup bit-exact).
func ComputeClassSubgroup(edges []SymEdge) []SlotPerm {
	var gens []SlotPerm
	var movedSlots []uint32
	for _, e := range edges {
		if !IsBijection(e.Perm) {
			continue
		}
		cp := CanonPerm(e.Perm)
		var added bool
		gens, added = insertSortedPerm(gens, cp)
		if added {
			for _, kv := range cp {
				if !slices.Contains(movedSlots, kv.Src) {
					movedSlots = append(movedSlots, kv.Src)
				}
			}
		}
	}
	capLim := subgroupCap(len(movedSlots))
	cur := []SlotPerm{nil} // identity []
	if len(gens) == 0 {
		return cur
	}
	genInvs := make([]SlotPerm, len(gens))
	for i, gen := range gens {
		genInvs[i] = PermInv(gen)
	}
	for round := 0; round <= capLim; round++ {
		prevLen := len(cur)
		snapshot := make([]SlotPerm, prevLen)
		copy(snapshot, cur)
		for _, p := range snapshot {
			for i, gen := range gens {
				cur, _ = insertSortedPerm(cur, CanonPerm(PermComp(gen, p)))
				cur, _ = insertSortedPerm(cur, CanonPerm(PermComp(genInvs[i], p)))
			}
		}
		if len(cur) == prevLen {
			break
		}
	}
	return cur
}

// AddBaseEdge adds a provenance-tagged base symmetry edge at baseEpoch and incrementally
// updates ONLY classID's symmetry subgroup.
func (g *SlottedEGraph) AddBaseEdge(edgeID, classID uint32, perm SlotPerm) bool {
	if !IsBijection(perm) {
		return false
	}
	cp := make(SlotPerm, len(perm))
	copy(cp, perm)
	e := SymEdge{
		EdgeID:  edgeID,
		Epoch:   g.baseEpoch,
		ClassID: classID,
		Perm:    cp,
	}
	g.classEdges[classID] = append(g.classEdges[classID], e)
	if !slices.Contains(g.edgeToClasses[edgeID], classID) {
		g.edgeToClasses[edgeID] = append(g.edgeToClasses[edgeID], classID)
	}
	g.classSyms[classID] = ComputeClassSubgroup(g.classEdges[classID])
	return true
}

// DeleteSlotEdge performs incremental DRed edge deletion: retracts all edges with edgeID
// and recomputes ONLY the affected e-class symmetry subgroup(s), leaving all other classes
// untouched. Returns the number of affected classes updated.
func (g *SlottedEGraph) DeleteSlotEdge(edgeID uint32) int {
	affected, ok := g.edgeToClasses[edgeID]
	if !ok || len(affected) == 0 {
		return 0
	}
	delete(g.edgeToClasses, edgeID)
	updated := 0
	for _, cid := range affected {
		es := g.classEdges[cid]
		w := 0
		for _, e := range es {
			if e.EdgeID != edgeID {
				es[w] = e
				w++
			}
		}
		if w == 0 {
			delete(g.classEdges, cid)
		} else {
			g.classEdges[cid] = es[:w]
		}
		// MUTANT_ANCHOR_M01_STALE_SYM_DELETE: incrementally retract affected class subgroup
		if w == 0 {
			delete(g.classSyms, cid)
		} else {
			g.classSyms[cid] = ComputeClassSubgroup(g.classEdges[cid])
		}
		updated++
	}
	return updated
}

// RebuildSlottedFromBase constructs a fresh SlottedEGraph by recomputing every active
// e-class symmetry subgroup from scratch from surviving edges (differential oracle).
func (g *SlottedEGraph) RebuildSlottedFromBase() *SlottedEGraph {
	out := &SlottedEGraph{
		baseEpoch:     g.baseEpoch,
		curEpoch:      g.curEpoch,
		classEdges:    make(map[uint32][]SymEdge, len(g.classEdges)),
		edgeToClasses: make(map[uint32][]uint32, len(g.edgeToClasses)),
		classSyms:     make(map[uint32][]SlotPerm, len(g.classEdges)),
		specTouched:   make(map[uint32]struct{}, len(g.specTouched)),
	}
	for cid, es := range g.classEdges {
		if len(es) == 0 {
			continue
		}
		cp := make([]SymEdge, len(es))
		copy(cp, es)
		out.classEdges[cid] = cp
		for _, e := range cp {
			if !slices.Contains(out.edgeToClasses[e.EdgeID], cid) {
				out.edgeToClasses[e.EdgeID] = append(out.edgeToClasses[e.EdgeID], cid)
			}
		}
		out.classSyms[cid] = ComputeClassSubgroup(cp)
	}
	for cid := range g.specTouched {
		out.specTouched[cid] = struct{}{}
	}
	return out
}

// ActiveSymmetries returns the canonical sorted symmetry subgroup of classID
// (defaulting to the trivial identity subgroup `[[]]` when absent).
func (g *SlottedEGraph) ActiveSymmetries(classID uint32) []SlotPerm {
	if syms, ok := g.classSyms[classID]; ok && len(syms) > 0 {
		return syms
	}
	return []SlotPerm{nil}
}

// ActiveClassIDs returns all active e-class IDs sorted strictly ascending.
func (g *SlottedEGraph) ActiveClassIDs() []uint32 {
	out := make([]uint32, 0, len(g.classSyms))
	for cid := range g.classSyms {
		out = append(out, cid)
	}
	slices.Sort(out)
	return out
}

// HasActiveSymmetry returns true iff canonicalized perm is active in classID's subgroup.
func (g *SlottedEGraph) HasActiveSymmetry(classID uint32, perm SlotPerm) bool {
	cp := CanonPerm(perm)
	syms := g.ActiveSymmetries(classID)
	_, found := slices.BinarySearchFunc(syms, cp, CmpPerm)
	return found
}

// CanonOrbit returns the canonical lexicographically least representative of t under
// classID's active symmetry subgroup (matching Spec.SlottedDRedSpec.canonOrbit bit-exact).
func (g *SlottedEGraph) CanonOrbit(classID uint32, t SlottedTerm) SlottedTerm {
	syms := g.ActiveSymmetries(classID)
	best := ApplyPermToTerm(syms[0], t)
	for i := 1; i < len(syms); i++ {
		cand := ApplyPermToTerm(syms[i], t)
		if CmpTerm(cand, best) < 0 {
			best = cand
		}
	}
	return best
}

// CanonOrbitHash hashes the canonical least-orbit representative of t under classID's
// active symmetry subgroup so every orbit member yields an identical hash.
func (g *SlottedEGraph) CanonOrbitHash(classID uint32, t SlottedTerm) uint64 {
	// MUTANT_ANCHOR_M02_NONCANONICAL_ORBIT_HASH: hash canonical least-orbit representative
	canon := g.CanonOrbit(classID, t)
	return HashTerm(canon)
}

// BeginSpeculative opens a fresh speculative epoch curEpoch+1, inserts all bijective ops,
// and incrementally refreshes ONLY touched class symmetry subgroups.
func (g *SlottedEGraph) BeginSpeculative(ops []SlotOp) uint32 {
	specEp := g.curEpoch + 1
	g.curEpoch = specEp
	touchedNow := make(map[uint32]struct{}, len(ops))
	for _, op := range ops {
		if !IsBijection(op.Perm) {
			continue
		}
		cp := make(SlotPerm, len(op.Perm))
		copy(cp, op.Perm)
		e := SymEdge{
			EdgeID:  op.EdgeID,
			Epoch:   specEp,
			ClassID: op.ClassID,
			Perm:    cp,
		}
		g.classEdges[op.ClassID] = append(g.classEdges[op.ClassID], e)
		if !slices.Contains(g.edgeToClasses[op.EdgeID], op.ClassID) {
			g.edgeToClasses[op.EdgeID] = append(g.edgeToClasses[op.EdgeID], op.ClassID)
		}
		touchedNow[op.ClassID] = struct{}{}
		g.specTouched[op.ClassID] = struct{}{}
	}
	for cid := range touchedNow {
		g.classSyms[cid] = ComputeClassSubgroup(g.classEdges[cid])
	}
	return specEp
}

// RollbackSpeculative incrementally retracts all speculative edges with Epoch > baseEpoch,
// restoring affected class symmetry subgroups to their exact base state and resetting
// curEpoch = baseEpoch.
func (g *SlottedEGraph) RollbackSpeculative() int {
	if g.curEpoch <= g.baseEpoch {
		return 0
	}
	repaired := 0
	for cid := range g.specTouched {
		es := g.classEdges[cid]
		w := 0
		var retractedIDs []uint32
		for _, e := range es {
			if e.Epoch <= g.baseEpoch {
				es[w] = e
				w++
			} else if !slices.Contains(retractedIDs, e.EdgeID) {
				retractedIDs = append(retractedIDs, e.EdgeID)
			}
		}
		if w == 0 {
			delete(g.classEdges, cid)
		} else {
			g.classEdges[cid] = es[:w]
		}
		// Clean reverse edge index strictly for retracted edge IDs no longer present on a surviving base edge in cid.
		for _, eid := range retractedIDs {
			stillHeld := false
			for i := 0; i < w; i++ {
				if es[i].EdgeID == eid {
					stillHeld = true
					break
				}
			}
			if stillHeld {
				continue
			}
			cids := g.edgeToClasses[eid]
			cw := 0
			for _, x := range cids {
				if x != cid {
					cids[cw] = x
					cw++
				}
			}
			if cw == 0 {
				delete(g.edgeToClasses, eid)
			} else {
				g.edgeToClasses[eid] = cids[:cw]
			}
		}
		// MUTANT_ANCHOR_M04_GHOST_SYM_ROLLBACK: restore affected class subgroup on rollback
		if w == 0 {
			delete(g.classSyms, cid)
		} else {
			g.classSyms[cid] = ComputeClassSubgroup(g.classEdges[cid])
		}
		repaired++
	}
	clear(g.specTouched)
	g.curEpoch = g.baseEpoch
	return repaired
}

// CommitSpeculative advances baseEpoch to curEpoch without resaturating subgroups.
func (g *SlottedEGraph) CommitSpeculative() {
	g.baseEpoch = g.curEpoch
	clear(g.specTouched)
}

// EqualSymTables returns true iff two SlottedEGraphs have identical active class symmetry tables.
func EqualSymTables(a, b *SlottedEGraph) bool {
	ca := a.ActiveClassIDs()
	cb := b.ActiveClassIDs()
	if !slices.Equal(ca, cb) {
		return false
	}
	for _, cid := range ca {
		sa := a.ActiveSymmetries(cid)
		sb := b.ActiveSymmetries(cid)
		if len(sa) != len(sb) {
			return false
		}
		for i := range sa {
			if !EqualPerm(sa[i], sb[i]) {
				return false
			}
		}
	}
	return true
}

// FormatCanonicalSymCount returns sorted class IDs and subgroup sizes for diagnostics.
func (g *SlottedEGraph) FormatCanonicalSymCount() [][2]int {
	cids := g.ActiveClassIDs()
	out := make([][2]int, len(cids))
	for i, cid := range cids {
		out[i] = [2]int{int(cid), len(g.ActiveSymmetries(cid))}
	}
	sort.Slice(out, func(i, j int) bool { return out[i][0] < out[j][0] })
	return out
}
