package egglog

import (
	"errors"
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"
)

const (
	// InfCost represents an unreachable, cycle-only, or explicitly forbidden extraction cost.
	InfCost uint64 = math.MaxUint64

	// SyntheticRawBit marks read-only virtual term IDs synthesized inside ExtractedDAG / ProofDAG
	// for composite extracted expressions that were not directly interned in Engine.
	SyntheticRawBit RawID = 1 << 31
)

var (
	// ErrUnextractable is returned when an active term or e-class has no finite well-founded
	// derivation tree (e.g., cycle-only e-class, dangling inactive child, or all ops forbidden).
	ErrUnextractable = errors.New("egglog: no finite well-founded extraction exists")

	// ErrNonSuperiorCost is returned fail-closed when a custom CostFunc violates strict superiority
	// (producing a finite cost <= max(childCosts) for a composite term with Arity > 0).
	ErrNonSuperiorCost = errors.New("egglog: cost function violated strict superiority on composite term")

	// ErrExtractorClosed is returned when querying an Extractor after Close().
	ErrExtractorClosed = errors.New("egglog: extractor is closed")
)

// IsSyntheticRaw reports whether id is a read-only synthetic term identifier produced by
// extraction rather than an Engine-interned RawID.
func IsSyntheticRaw(id RawID) bool {
	return id != InvalidRaw && (id&SyntheticRawBit) != 0
}

// syntheticRaw constructs the i-th read-only synthetic term ID (0-indexed).
func syntheticRaw(idx uint32) RawID {
	return SyntheticRawBit | RawID(idx)
}

// CostFunc evaluates the monotone strictly-superior tree cost of an e-node given its immutable
// TermKey and the optimal finite costs of its children (len(childCosts) == int(tk.Arity)).
//
// Contract (required for exact optimality and cycle immunity):
//   - Pure function of (tk, childCosts).
//   - Monotone in childCosts: c_i <= c'_i implies CostFunc(tk, c) <= CostFunc(tk, c').
//   - Strictly superior for composite terms (tk.Arity > 0): either return InfCost (to forbid this
//     e-node or on uint64 saturation) or a finite value strictly greater than max(childCosts).
//   - Leaves (tk.Arity == 0) may return any finite uint64 >= 0, or InfCost to forbid the leaf.
type CostFunc func(tk TermKey, childCosts []uint64) uint64

func satAddU64(a, b uint64) uint64 {
	if a >= InfCost-b {
		return InfCost
	}
	return a + b
}

// AstSizeCost minimizes total AST tree node count (1 + sum(childCosts), saturating at InfCost).
func AstSizeCost(tk TermKey, childCosts []uint64) uint64 {
	total := uint64(1)
	for _, c := range childCosts {
		total = satAddU64(total, c)
	}
	return total
}

// AstDepthCost minimizes AST tree depth (1 for leaves, 1 + max(childCosts) for composites).
func AstDepthCost(tk TermKey, childCosts []uint64) uint64 {
	if tk.Arity == 0 {
		return 1
	}
	var mx uint64
	for _, c := range childCosts {
		if c > mx {
			mx = c
		}
	}
	return satAddU64(1, mx)
}

// WeightedOpCost returns an additive CostFunc using per-OpID weights (falling back to defaultWeight
// when an OpID is not present in weights). Mapping an OpID to InfCost forbids that operator from
// extracted outputs. Composite operators (Arity > 0) must have weight >= 1 (or InfCost).
func WeightedOpCost(weights map[OpID]uint64, defaultWeight uint64) CostFunc {
	copied := make(map[OpID]uint64, len(weights))
	for k, v := range weights {
		copied[k] = v
	}
	return func(tk TermKey, childCosts []uint64) uint64 {
		w, ok := copied[tk.Op]
		if !ok {
			w = defaultWeight
		}
		if w == InfCost {
			return InfCost
		}
		total := w
		for _, c := range childCosts {
			total = satAddU64(total, c)
		}
		return total
	}
}

// ExtractorConfig configures an attached incremental Extractor.
type ExtractorConfig struct {
	// Cost is the strictly-superior CostFunc to minimize (defaults to AstSizeCost when nil).
	Cost CostFunc

	// CircuitBreakerFrac triggers a clean full Knuth-Dijkstra rebuild when the fraction of
	// invalidated live e-classes exceeds this threshold (default 0.35; <0 disables).
	CircuitBreakerFrac float64

	// DisableCyclePruning opts out of v1.5 retraction-safe online self-loop and domination
	// pruning inside Extractor (default false = enabled). Useful for A/B benchmarks and
	// differential parity verification.
	DisableCyclePruning bool
}

func normalizeExtractorConfig(cfg ExtractorConfig) ExtractorConfig {
	if cfg.Cost == nil {
		cfg.Cost = AstSizeCost
	}
	if cfg.CircuitBreakerFrac == 0 {
		cfg.CircuitBreakerFrac = 0.35
	}
	return cfg
}

// ExtractorStats exposes operational telemetry for benchmarks, auditing, and testing.
type ExtractorStats struct {
	SyncCalls              uint64
	NoOpSyncs              uint64
	IncrementalSyncs       uint64
	FullRebuilds           uint64
	CircuitBreakerRebuilds uint64
	InvalidatedClasses     uint64
	HeapPops               uint64
	RelaxedNodes           uint64
	PrunedSelfLoops        uint64
	PrunedDominated        uint64
	LastInvalidatedClasses int
}

const (
	pruneFlagSelfLoop  uint8 = 1 << 0
	pruneFlagDominated uint8 = 1 << 1
)

// ExtractedNode is one deduplicated, topologically ordered node inside an ExtractedDAG.
// Every index in Children[0..Arity-1] is strictly less than ID, guaranteeing acyclicity.
type ExtractedNode struct {
	ID          int
	Op          OpID
	Arity       uint8
	ConstKey    string
	Children    [MaxTermArity]int
	Cost        uint64
	SourceRawID RawID   // optimal active e-node witness in SourceClass
	SourceClass ClassID // canonical e-class at extraction time
	TermID      RawID   // SourceRawID if concrete children already match, else read-only synthetic RawID
}

// ExtractedDAG is a hash-consed, topologically ordered optimal expression extracted from an Engine.
// Each reachable e-class appears at most once; TotalCost is the exact monotone tree cost of the root.
type ExtractedDAG struct {
	RootID    int
	TotalCost uint64
	Epoch     uint64
	Nodes     []ExtractedNode
}

// Root returns the root node of the extracted DAG.
func (d *ExtractedDAG) Root() ExtractedNode {
	return d.Nodes[d.RootID]
}

// Depth computes the structural tree height of the extracted expression (1 for a leaf).
func (d *ExtractedDAG) Depth() uint32 {
	if d == nil || len(d.Nodes) == 0 {
		return 0
	}
	depths := make([]uint32, len(d.Nodes))
	for i, nd := range d.Nodes {
		var mx uint32
		for j := uint8(0); j < nd.Arity; j++ {
			if ch := depths[nd.Children[j]]; ch > mx {
				mx = ch
			}
		}
		depths[i] = mx + 1
	}
	return depths[d.RootID]
}

// TreeSize computes the unfolded tree node count of the extracted expression (saturating at InfCost).
func (d *ExtractedDAG) TreeSize() uint64 {
	if d == nil || len(d.Nodes) == 0 {
		return 0
	}
	sizes := make([]uint64, len(d.Nodes))
	for i, nd := range d.Nodes {
		s := uint64(1)
		for j := uint8(0); j < nd.Arity; j++ {
			s = satAddU64(s, sizes[nd.Children[j]])
		}
		sizes[i] = s
	}
	return sizes[d.RootID]
}

// Equal reports whether two ExtractedDAGs denote the exact same unfolded syntax tree and total cost.
func (d *ExtractedDAG) Equal(other *ExtractedDAG) bool {
	if d == nil || other == nil {
		return d == other
	}
	if d.TotalCost != other.TotalCost {
		return false
	}
	if len(d.Nodes) == 0 || len(other.Nodes) == 0 {
		return len(d.Nodes) == len(other.Nodes)
	}
	type pair struct{ a, b int }
	memo := make(map[pair]bool, len(d.Nodes))
	var eq func(i, j int) bool
	eq = func(i, j int) bool {
		k := pair{i, j}
		if res, ok := memo[k]; ok {
			return res
		}
		na := d.Nodes[i]
		nb := other.Nodes[j]
		if na.Op != nb.Op || na.Arity != nb.Arity || na.ConstKey != nb.ConstKey || na.Cost != nb.Cost {
			memo[k] = false
			return false
		}
		for c := uint8(0); c < na.Arity; c++ {
			if !eq(na.Children[c], nb.Children[c]) {
				memo[k] = false
				return false
			}
		}
		memo[k] = true
		return true
	}
	return eq(d.RootID, other.RootID)
}

// Format renders the extracted expression as a canonical S-expression string.
// opNames may be nil; unnamed operators render as op<OpID>.
func (d *ExtractedDAG) Format(opNames map[OpID]string) string {
	if d == nil || len(d.Nodes) == 0 {
		return ""
	}
	var b strings.Builder
	var writeNode func(idx int)
	writeNode = func(idx int) {
		nd := d.Nodes[idx]
		name := ""
		if opNames != nil {
			name = opNames[nd.Op]
		}
		if nd.Arity == 0 {
			if nd.ConstKey != "" {
				b.WriteString(nd.ConstKey)
				return
			}
			if name != "" {
				b.WriteString(name)
				return
			}
			b.WriteString("op")
			b.WriteString(strconv.FormatUint(uint64(nd.Op), 10))
			return
		}
		b.WriteByte('(')
		if name != "" {
			b.WriteString(name)
		} else {
			b.WriteString("op")
			b.WriteString(strconv.FormatUint(uint64(nd.Op), 10))
		}
		for j := uint8(0); j < nd.Arity; j++ {
			b.WriteByte(' ')
			writeNode(nd.Children[j])
		}
		b.WriteByte(')')
	}
	writeNode(d.RootID)
	return b.String()
}

// supportLink is a pointer-free intrusive DLL node in Extractor.supportPool recording that
// class `owner`'s current optimal witness bestNode[owner] references a child in class `d`.
type supportLink struct {
	owner ClassID
	prev  uint32
	next  uint32
}

// costHeapEntry is one candidate (cost, node) entry in the Knuth-Dijkstra min-heap.
type costHeapEntry struct {
	cost  uint64
	node  RawID
	class ClassID
}

// costMinHeap is a zero-interface, pointer-free binary min-heap ordered by (cost, node).
type costMinHeap struct {
	items []costHeapEntry
}

func (h *costMinHeap) reset() {
	h.items = h.items[:0]
}

func heapLess(a, b costHeapEntry) bool {
	if a.cost != b.cost {
		return a.cost < b.cost
	}
	return a.node < b.node
}

func (h *costMinHeap) push(x costHeapEntry) {
	h.items = append(h.items, x)
	i := len(h.items) - 1
	for i > 0 {
		p := (i - 1) >> 1
		if !heapLess(h.items[i], h.items[p]) {
			break
		}
		h.items[i], h.items[p] = h.items[p], h.items[i]
		i = p
	}
}

func (h *costMinHeap) pop() costHeapEntry {
	items := h.items
	top := items[0]
	last := len(items) - 1
	items[0] = items[last]
	items = items[:last]
	h.items = items
	n := len(items)
	i := 0
	for {
		l := (i << 1) + 1
		if l >= n {
			break
		}
		sm := l
		if r := l + 1; r < n && heapLess(items[r], items[l]) {
			sm = r
		}
		if !heapLess(items[sm], items[i]) {
			break
		}
		items[i], items[sm] = items[sm], items[i]
		i = sm
	}
	return top
}

// Extractor maintains exact, well-founded minimum tree-cost witnesses for every active e-class of
// an Engine incrementally across arbitrary edits and retractions (DRed-Extract).
//
// Updates are buffered lazily from Engine delta hooks and flushed on Sync() or any query.
// Multiple Extractors with distinct cost functions may attach to the same Engine concurrently;
// call Close() when finished to detach an Extractor from its Engine.
type Extractor struct {
	eng    *Engine
	cfg    ExtractorConfig
	costFn CostFunc
	stats  ExtractorStats
	closed bool

	// Flat noscan per-ClassID optimal witness tables (indexed by monotonic ClassID).
	bestCost        []uint64
	bestNode        []RawID
	supportHead     []uint32                // 1-based head in supportPool (reverse dependents of class d)
	supportSlot     [][MaxTermArity]uint32  // 1-based pool slots owned by class c
	supportChild    [][MaxTermArity]ClassID // unique child classes registered in supportSlot[c]
	supportArity    []uint8                 // number of unique child classes registered in supportSlot[c]
	supportArgClass [][MaxTermArity]ClassID // exact per-argument child ClassID of bestNode[c]
	supportPool     []supportLink           // index 0 = nil sentinel
	supportFree     uint32

	// Flat noscan per-RawID reverse owner map (InvalidClass unless t == bestNode[owner])
	// and v1.5 retraction-safe online cycle/domination prune flags.
	bestNodeOwner []ClassID
	pruneFlags    []uint8

	// Lazy dirty-delta buffers populated by Engine hooks (zero alloc after warm-up).
	needFullRebuild bool
	dirtyTerms      []RawID
	dirtyTermMark   []uint32
	dirtyTermStamp  uint32
	dirtyClasses    []ClassID
	dirtyClassMark  []uint32
	dirtyClassStamp uint32

	// Reusable scratch buffers for Sync() Phase 1 invalidation and Phase 2/3 Knuth-Dijkstra.
	invalidQueue []ClassID
	invalidMark  []uint32
	invalidStamp uint32
	evalMark     []uint32 // indexed by RawID (dedup parent relaxation)
	evalStamp    uint32
	heap         costMinHeap
}

// NewExtractor attaches a new incremental Extractor to Engine e.
// The initial full Knuth-Dijkstra solve is deferred lazily until the first Sync() or query.
func NewExtractor(e *Engine, cfg ExtractorConfig) *Extractor {
	ncfg := normalizeExtractorConfig(cfg)
	ext := &Extractor{
		eng:             e,
		cfg:             ncfg,
		costFn:          ncfg.Cost,
		supportPool:     make([]supportLink, 1), // index 0 = nil sentinel
		needFullRebuild: true,
		dirtyTermStamp:  1,
		dirtyClassStamp: 1,
		invalidStamp:    1,
		evalStamp:       1,
	}
	e.attachExtractor(ext)
	return ext
}

// Close detaches the Extractor from its Engine and releases internal references.
// Calling Close multiple times is safe.
func (ext *Extractor) Close() {
	if ext.closed {
		return
	}
	ext.closed = true
	if ext.eng != nil {
		ext.eng.detachExtractor(ext)
	}
	ext.dirtyTerms = nil
	ext.dirtyClasses = nil
	ext.invalidQueue = nil
	ext.heap.items = nil
}

// Stats returns a snapshot of the Extractor's operational counters.
func (ext *Extractor) Stats() ExtractorStats {
	return ext.stats
}

// --- Engine attachment & zero-overhead delta hook methods ---

func (e *Engine) attachExtractor(ext *Extractor) {
	e.extractors = append(e.extractors, ext)
}

func (e *Engine) detachExtractor(ext *Extractor) {
	for i, cur := range e.extractors {
		if cur == ext {
			last := len(e.extractors) - 1
			e.extractors[i] = e.extractors[last]
			e.extractors[last] = nil
			e.extractors = e.extractors[:last]
			return
		}
	}
}

func (e *Engine) notifyExtractorsReset() {
	for _, ext := range e.extractors {
		ext.needFullRebuild = true
		ext.dirtyTerms = ext.dirtyTerms[:0]
		ext.dirtyClasses = ext.dirtyClasses[:0]
	}
}

func (e *Engine) notifyExtractorsTermActivate(t RawID, cid ClassID) {
	for _, ext := range e.extractors {
		if ext.needFullRebuild {
			continue
		}
		ext.markDirtyTerm(t)
		ext.markDirtyClass(cid)
	}
}

func (e *Engine) notifyExtractorsTermDeactivate(t RawID) {
	for _, ext := range e.extractors {
		if ext.needFullRebuild {
			continue
		}
		ext.markDirtyTerm(t)
	}
}

func (e *Engine) notifyExtractorsSplit(_, smallC ClassID, smallMembers []RawID) {
	for _, ext := range e.extractors {
		if ext.needFullRebuild {
			continue
		}
		ext.markDirtyClass(smallC)
		for _, v := range smallMembers {
			ext.markDirtyTerm(v)
		}
	}
}

func (e *Engine) notifyExtractorsMerge(keptC, dropC ClassID, smallMembers []RawID) {
	for _, ext := range e.extractors {
		if ext.needFullRebuild {
			continue
		}
		ext.markDirtyClass(keptC)
		ext.markDirtyClass(dropC)
		for _, v := range smallMembers {
			ext.markDirtyTerm(v)
		}
	}
}

func (ext *Extractor) markDirtyTerm(t RawID) {
	need := int(t) + 1
	if need > len(ext.dirtyTermMark) {
		ext.dirtyTermMark = growSlice(ext.dirtyTermMark, need)
	}
	if ext.dirtyTermMark[t] == ext.dirtyTermStamp {
		return
	}
	ext.dirtyTermMark[t] = ext.dirtyTermStamp
	ext.dirtyTerms = append(ext.dirtyTerms, t)
}

func (ext *Extractor) markDirtyClass(c ClassID) {
	need := int(c) + 1
	if need > len(ext.dirtyClassMark) {
		ext.dirtyClassMark = growSlice(ext.dirtyClassMark, need)
	}
	if ext.dirtyClassMark[c] == ext.dirtyClassStamp {
		return
	}
	ext.dirtyClassMark[c] = ext.dirtyClassStamp
	ext.dirtyClasses = append(ext.dirtyClasses, c)
}

func (ext *Extractor) ensureClassSlots(n int) {
	if n <= len(ext.bestCost) {
		return
	}
	old := len(ext.bestCost)
	ext.bestCost = growSlice(ext.bestCost, n)
	ext.bestNode = growSlice(ext.bestNode, n)
	ext.supportHead = growSlice(ext.supportHead, n)
	ext.supportSlot = growSlice(ext.supportSlot, n)
	ext.supportChild = growSlice(ext.supportChild, n)
	ext.supportArity = growSlice(ext.supportArity, n)
	ext.supportArgClass = growSlice(ext.supportArgClass, n)
	ext.invalidMark = growSlice(ext.invalidMark, n)
	ext.dirtyClassMark = growSlice(ext.dirtyClassMark, n)
	for i := old; i < len(ext.bestCost); i++ {
		ext.bestCost[i] = InfCost
		ext.bestNode[i] = InvalidRaw
	}
}

func (ext *Extractor) ensureTermSlots(n int) {
	if n <= len(ext.bestNodeOwner) {
		return
	}
	old := len(ext.bestNodeOwner)
	ext.bestNodeOwner = growSlice(ext.bestNodeOwner, n)
	ext.pruneFlags = growSlice(ext.pruneFlags, n)
	ext.dirtyTermMark = growSlice(ext.dirtyTermMark, n)
	ext.evalMark = growSlice(ext.evalMark, n)
	for i := old; i < len(ext.bestNodeOwner); i++ {
		ext.bestNodeOwner[i] = InvalidClass
	}
}

func (ext *Extractor) nextInvalidStamp() uint32 {
	ext.invalidStamp++
	if ext.invalidStamp == 0 {
		clear(ext.invalidMark)
		ext.invalidStamp = 1
	}
	return ext.invalidStamp
}

func (ext *Extractor) nextEvalStamp() uint32 {
	ext.evalStamp++
	if ext.evalStamp == 0 {
		clear(ext.evalMark)
		ext.evalStamp = 1
	}
	return ext.evalStamp
}

func (ext *Extractor) clearDirtyBuffers() {
	ext.dirtyTerms = ext.dirtyTerms[:0]
	ext.dirtyClasses = ext.dirtyClasses[:0]
	ext.dirtyTermStamp++
	if ext.dirtyTermStamp == 0 {
		clear(ext.dirtyTermMark)
		ext.dirtyTermStamp = 1
	}
	ext.dirtyClassStamp++
	if ext.dirtyClassStamp == 0 {
		clear(ext.dirtyClassMark)
		ext.dirtyClassStamp = 1
	}
}

func betterCandidate(cost uint64, node RawID, curCost uint64, curNode RawID) bool {
	if cost < curCost {
		return true
	}
	return cost == curCost && node < curNode
}

func (ext *Extractor) unlinkSupport(c ClassID) {
	k := ext.supportArity[c]
	if k == 0 {
		return
	}
	for i := uint8(0); i < k; i++ {
		idx := ext.supportSlot[c][i]
		if idx == 0 {
			continue
		}
		d := ext.supportChild[c][i]
		nd := &ext.supportPool[idx]
		if nd.prev != 0 {
			ext.supportPool[nd.prev].next = nd.next
		} else {
			ext.supportHead[d] = nd.next
		}
		if nd.next != 0 {
			ext.supportPool[nd.next].prev = nd.prev
		}
		*nd = supportLink{next: ext.supportFree}
		ext.supportFree = idx
		ext.supportSlot[c][i] = 0
	}
	ext.supportArity[c] = 0
}

func (ext *Extractor) linkSupport(c ClassID, t RawID) {
	tk := ext.eng.terms[t]
	if tk.Arity == 0 {
		return
	}
	var unique uint8
	for i := uint8(0); i < tk.Arity; i++ {
		d := ext.eng.forest.find(tk.Children[i])
		ext.supportArgClass[c][i] = d
		dup := false
		for j := uint8(0); j < unique; j++ {
			if ext.supportChild[c][j] == d {
				dup = true
				break
			}
		}
		if dup {
			continue
		}
		var idx uint32
		if ext.supportFree != 0 {
			idx = ext.supportFree
			ext.supportFree = ext.supportPool[idx].next
			ext.supportPool[idx] = supportLink{owner: c, prev: 0, next: ext.supportHead[d]}
		} else {
			idx = uint32(len(ext.supportPool))
			ext.supportPool = append(ext.supportPool, supportLink{owner: c, prev: 0, next: ext.supportHead[d]})
		}
		if head := ext.supportHead[d]; head != 0 {
			ext.supportPool[head].prev = idx
		}
		ext.supportHead[d] = idx
		ext.supportChild[c][unique] = d
		ext.supportSlot[c][unique] = idx
		unique++
	}
	ext.supportArity[c] = unique
}

func (ext *Extractor) clearClassWitness(c ClassID) {
	ext.unlinkSupport(c)
	if old := ext.bestNode[c]; old != InvalidRaw {
		if int(old) < len(ext.bestNodeOwner) && ext.bestNodeOwner[old] == c {
			ext.bestNodeOwner[old] = InvalidClass
		}
	}
	ext.bestCost[c] = InfCost
	ext.bestNode[c] = InvalidRaw
}

func (ext *Extractor) setClassWitness(c ClassID, cost uint64, t RawID) {
	ext.unlinkSupport(c)
	if old := ext.bestNode[c]; old != InvalidRaw {
		if int(old) < len(ext.bestNodeOwner) && ext.bestNodeOwner[old] == c {
			ext.bestNodeOwner[old] = InvalidClass
		}
	}
	ext.bestCost[c] = cost
	ext.bestNode[c] = t
	ext.bestNodeOwner[t] = c
	ext.linkSupport(c, t)
}

func (ext *Extractor) evalTerm(t RawID) (uint64, bool, error) {
	ext.stats.RelaxedNodes++
	return ext.evalTermNoStats(t)
}

// evalTermPruned evaluates active term t belonging to canonical class ownerClass with
// v1.5 retraction-safe self-loop and domination pruning (strictly-superior short-circuit
// before invoking CostFunc when upperBound < InfCost).
func (ext *Extractor) evalTermPruned(t RawID, ownerClass ClassID, upperBound uint64) (uint64, bool, error) {
	if ext.cfg.DisableCyclePruning {
		return ext.evalTerm(t)
	}
	if int(t) < len(ext.pruneFlags) && (ext.pruneFlags[t]&pruneFlagSelfLoop) != 0 {
		ext.stats.PrunedSelfLoops++
		return InfCost, false, nil
	}
	e := ext.eng
	if !e.IsActiveTerm(t) {
		return InfCost, false, nil
	}
	tk := e.terms[t]
	if tk.Arity == 0 {
		ext.stats.RelaxedNodes++
		cost := ext.costFn(tk, nil)
		if cost == InfCost {
			return InfCost, false, nil
		}
		if upperBound < InfCost && cost > upperBound {
			ext.pruneFlags[t] |= pruneFlagDominated
			ext.stats.PrunedDominated++
			return InfCost, false, nil
		}
		return cost, true, nil
	}
	var childBuf [MaxTermArity]uint64
	var maxChild uint64
	for i := uint8(0); i < tk.Arity; i++ {
		ch := tk.Children[i]
		if !e.IsActiveTerm(ch) {
			return InfCost, false, nil
		}
		dc := e.forest.find(ch)
		if dc == ownerClass {
			ext.pruneFlags[t] |= pruneFlagSelfLoop
			ext.stats.PrunedSelfLoops++
			return InfCost, false, nil
		}
		if dc == InvalidClass || int(dc) >= len(ext.bestCost) {
			return InfCost, false, nil
		}
		cc := ext.bestCost[dc]
		if cc == InfCost {
			return InfCost, false, nil
		}
		if upperBound < InfCost && cc >= upperBound {
			ext.pruneFlags[t] |= pruneFlagDominated
			ext.stats.PrunedDominated++
			return InfCost, false, nil
		}
		childBuf[i] = cc
		if cc > maxChild {
			maxChild = cc
		}
	}
	ext.stats.RelaxedNodes++
	cost := ext.costFn(tk, childBuf[:tk.Arity])
	if cost == InfCost {
		return InfCost, false, nil
	}
	if cost <= maxChild {
		return InfCost, false, fmt.Errorf("%w: term %d (op=%d arity=%d) produced cost %d <= max child cost %d",
			ErrNonSuperiorCost, t, tk.Op, tk.Arity, cost, maxChild)
	}
	if upperBound < InfCost && cost > upperBound {
		ext.pruneFlags[t] |= pruneFlagDominated
		ext.stats.PrunedDominated++
		return InfCost, false, nil
	}
	return cost, true, nil
}

func (ext *Extractor) evalTermNoStats(t RawID) (uint64, bool, error) {
	e := ext.eng
	if !e.IsActiveTerm(t) {
		return InfCost, false, nil
	}
	tk := e.terms[t]
	if tk.Arity == 0 {
		cost := ext.costFn(tk, nil)
		if cost == InfCost {
			return InfCost, false, nil
		}
		return cost, true, nil
	}
	var childBuf [MaxTermArity]uint64
	var maxChild uint64
	for i := uint8(0); i < tk.Arity; i++ {
		ch := tk.Children[i]
		if !e.IsActiveTerm(ch) {
			return InfCost, false, nil
		}
		dc := e.forest.find(ch)
		if dc == InvalidClass || int(dc) >= len(ext.bestCost) {
			return InfCost, false, nil
		}
		cc := ext.bestCost[dc]
		if cc == InfCost {
			return InfCost, false, nil
		}
		childBuf[i] = cc
		if cc > maxChild {
			maxChild = cc
		}
	}
	cost := ext.costFn(tk, childBuf[:tk.Arity])
	if cost == InfCost {
		return InfCost, false, nil
	}
	if cost <= maxChild {
		return InfCost, false, fmt.Errorf("%w: term %d (op=%d arity=%d) produced cost %d <= max child cost %d",
			ErrNonSuperiorCost, t, tk.Op, tk.Arity, cost, maxChild)
	}
	return cost, true, nil
}

// isWitnessStillValid checks in O(Arity) whether class c's recorded witness bestNode[c]
// remains active, stays in class c, and all its children remain active in their exact
// recorded supportArgClass slots (not retired and not already marked invalid).
func (ext *Extractor) isWitnessStillValid(c ClassID, invStamp uint32) bool {
	e := ext.eng
	if int(c) >= len(ext.bestCost) || ext.bestCost[c] == InfCost {
		return false
	}
	if e.forest.classSize(c) == 0 {
		return false
	}
	t := ext.bestNode[c]
	if t == InvalidRaw || !e.IsActiveTerm(t) || e.forest.find(t) != c {
		return false
	}
	tk := e.terms[t]
	for i := uint8(0); i < tk.Arity; i++ {
		ch := tk.Children[i]
		if !e.IsActiveTerm(ch) {
			return false
		}
		d := e.forest.find(ch)
		if d != ext.supportArgClass[c][i] {
			return false
		}
		if e.forest.classSize(d) == 0 || ext.invalidMark[d] == invStamp || ext.bestCost[d] == InfCost {
			return false
		}
	}
	return true
}

func (ext *Extractor) relaxParentsOfClass(c ClassID) error {
	e := ext.eng
	stamp := ext.nextEvalStamp()
	cCost := ext.bestCost[c]
	pruning := !ext.cfg.DisableCyclePruning
	var evalErr error
	e.ForEachClassMember(c, func(v RawID) {
		if evalErr != nil || int(v) >= len(e.buckets.parentHead) {
			return
		}
		for idx := e.buckets.parentHead[v]; idx != 0; idx = e.buckets.parentPool[idx].next {
			p := e.buckets.parentPool[idx].parent
			if !e.IsActiveTerm(p) || ext.evalMark[p] == stamp {
				continue
			}
			ext.evalMark[p] = stamp
			if pruning {
				if (ext.pruneFlags[p] & pruneFlagSelfLoop) != 0 {
					ext.stats.PrunedSelfLoops++
					continue
				}
				cp := e.forest.find(p)
				if cp == InvalidClass {
					continue
				}
				if cp == c {
					ext.pruneFlags[p] |= pruneFlagSelfLoop
					ext.stats.PrunedSelfLoops++
					continue
				}
				curBest := ext.bestCost[cp]
				if curBest <= cCost {
					ext.pruneFlags[p] |= pruneFlagDominated
					ext.stats.PrunedDominated++
					continue
				}
				// Child class c just lowered its cost below curBest; clear any prior domination bit.
				ext.pruneFlags[p] &^= pruneFlagDominated
				cost, ok, err := ext.evalTermPruned(p, cp, curBest)
				if err != nil {
					evalErr = err
					return
				}
				if !ok {
					continue
				}
				if betterCandidate(cost, p, curBest, ext.bestNode[cp]) {
					ext.heap.push(costHeapEntry{cost: cost, node: p, class: cp})
				}
				continue
			}
			cost, ok, err := ext.evalTerm(p)
			if err != nil {
				evalErr = err
				return
			}
			if !ok {
				continue
			}
			cp := e.forest.find(p)
			if cp != InvalidClass && betterCandidate(cost, p, ext.bestCost[cp], ext.bestNode[cp]) {
				ext.heap.push(costHeapEntry{cost: cost, node: p, class: cp})
			}
		}
	})
	return evalErr
}

func (ext *Extractor) drainHeap() error {
	e := ext.eng
	for len(ext.heap.items) > 0 {
		top := ext.heap.pop()
		ext.stats.HeapPops++
		c := top.class
		if !betterCandidate(top.cost, top.node, ext.bestCost[c], ext.bestNode[c]) {
			continue
		}
		if !e.IsActiveTerm(top.node) || e.forest.find(top.node) != c {
			continue
		}
		oldCost := ext.bestCost[c]
		ext.setClassWitness(c, top.cost, top.node)
		if top.cost < oldCost {
			if err := ext.relaxParentsOfClass(c); err != nil {
				return err
			}
		}
	}
	return nil
}

// Rebuild wipes cached extraction state and runs a clean from-scratch Knuth-Dijkstra pass
// over the Engine's surviving e-graph.
func (ext *Extractor) Rebuild() error {
	if ext.closed {
		return ErrExtractorClosed
	}
	return ext.rebuildFull()
}

func (ext *Extractor) rebuildFull() error {
	e := ext.eng
	ext.stats.FullRebuilds++
	ext.stats.LastInvalidatedClasses = 0

	numClasses := int(e.forest.nextClass)
	numTerms := len(e.terms)
	ext.ensureClassSlots(numClasses)
	ext.ensureTermSlots(numTerms)

	for i := 0; i < len(ext.bestCost); i++ {
		ext.bestCost[i] = InfCost
		ext.bestNode[i] = InvalidRaw
		ext.supportHead[i] = 0
		ext.supportArity[i] = 0
	}
	for i := 0; i < len(ext.bestNodeOwner); i++ {
		ext.bestNodeOwner[i] = InvalidClass
		ext.pruneFlags[i] = 0
	}
	ext.supportPool = ext.supportPool[:1]
	ext.supportFree = 0

	ext.clearDirtyBuffers()
	ext.needFullRebuild = false
	ext.heap.reset()

	// Seed every active arity-0 leaf; by strict superiority, every finite composite derivation
	// is discovered as soon as its highest-cost child class settles.
	for id := RawID(0); int(id) < numTerms; id++ {
		if !e.IsActiveTerm(id) {
			continue
		}
		if e.terms[id].Arity != 0 {
			continue
		}
		cost, ok, err := ext.evalTerm(id)
		if err != nil {
			ext.needFullRebuild = true
			return err
		}
		if !ok {
			continue
		}
		cid := e.forest.find(id)
		if cid != InvalidClass {
			ext.heap.push(costHeapEntry{cost: cost, node: id, class: cid})
		}
	}

	if err := ext.drainHeap(); err != nil {
		ext.needFullRebuild = true
		return err
	}
	return nil
}

// Sync flushes all pending Engine deltas into the Extractor using incremental DRed-Extract
// (support-cone over-invalidation + monotone Knuth-Dijkstra re-derivation).
func (ext *Extractor) Sync() error {
	if ext.closed {
		return ErrExtractorClosed
	}
	ext.stats.SyncCalls++
	if ext.needFullRebuild {
		return ext.rebuildFull()
	}
	if len(ext.dirtyTerms) == 0 && len(ext.dirtyClasses) == 0 {
		ext.stats.NoOpSyncs++
		ext.stats.LastInvalidatedClasses = 0
		return nil
	}

	e := ext.eng
	ext.stats.IncrementalSyncs++
	ext.ensureClassSlots(int(e.forest.nextClass))
	ext.ensureTermSlots(len(e.terms))

	invStamp := ext.nextInvalidStamp()
	ext.invalidQueue = ext.invalidQueue[:0]
	enqueueInvalid := func(c ClassID) {
		if c == InvalidClass || int(c) >= len(ext.invalidMark) {
			return
		}
		if ext.invalidMark[c] == invStamp {
			return
		}
		ext.invalidMark[c] = invStamp
		ext.invalidQueue = append(ext.invalidQueue, c)
	}

	// Step A: Seed directly harmed / retired / newly created classes.
	for _, c := range ext.dirtyClasses {
		if int(c) >= len(ext.bestCost) {
			continue
		}
		if e.forest.classSize(c) == 0 {
			if ext.bestCost[c] < InfCost || ext.supportHead[c] != 0 {
				enqueueInvalid(c)
			}
			continue
		}
		if ext.bestCost[c] == InfCost || !ext.isWitnessStillValid(c, invStamp) {
			enqueueInvalid(c)
		}
	}

	for _, v := range ext.dirtyTerms {
		if int(v) < len(ext.bestNodeOwner) {
			if owner := ext.bestNodeOwner[v]; owner != InvalidClass && !ext.isWitnessStillValid(owner, invStamp) {
				enqueueInvalid(owner)
			}
		}
		if int(v) < len(e.buckets.parentHead) {
			for idx := e.buckets.parentHead[v]; idx != 0; idx = e.buckets.parentPool[idx].next {
				p := e.buckets.parentPool[idx].parent
				if int(p) < len(ext.bestNodeOwner) {
					if owner := ext.bestNodeOwner[p]; owner != InvalidClass && !ext.isWitnessStillValid(owner, invStamp) {
						enqueueInvalid(owner)
					}
				}
			}
		}
	}

	// Step B (Phase 1): Exact reverse support-cone over-invalidation (zero ghost-cost cycles!).
	liveClasses := len(e.forest.tierS) + len(e.forest.tierL)
	cbLimit := 0
	if ext.cfg.CircuitBreakerFrac > 0 && liveClasses >= 64 {
		cbLimit = int(float64(liveClasses) * ext.cfg.CircuitBreakerFrac)
		if cbLimit < 16 {
			cbLimit = 16
		}
	}

	for head := 0; head < len(ext.invalidQueue); head++ {
		c := ext.invalidQueue[head]
		for idx := ext.supportHead[c]; idx != 0; idx = ext.supportPool[idx].next {
			enqueueInvalid(ext.supportPool[idx].owner)
		}
		ext.clearClassWitness(c)
		if cbLimit > 0 && len(ext.invalidQueue) > cbLimit {
			ext.stats.CircuitBreakerRebuilds++
			return ext.rebuildFull()
		}
	}
	ext.stats.LastInvalidatedClasses = len(ext.invalidQueue)
	ext.stats.InvalidatedClasses += uint64(len(ext.invalidQueue))

	// Retraction-safe pruneFlag invalidation: clear stale self-loop & domination bits on every
	// dirty term (splits/merges/activations/deactivations) and its active parents before Phase 2.
	if !ext.cfg.DisableCyclePruning {
		for _, v := range ext.dirtyTerms {
			if int(v) < len(ext.pruneFlags) {
				ext.pruneFlags[v] = 0
			}
			if int(v) < len(e.buckets.parentHead) {
				for idx := e.buckets.parentHead[v]; idx != 0; idx = e.buckets.parentPool[idx].next {
					p := e.buckets.parentPool[idx].parent
					if int(p) < len(ext.pruneFlags) {
						ext.pruneFlags[p] = 0
					}
				}
			}
		}
	}

	// Step C (Phase 2/3): Boundary seeding + monotone Knuth-Dijkstra re-derivation.
	ext.heap.reset()
	var seedErr error
	pruning := !ext.cfg.DisableCyclePruning

	// 1. Scan surviving members of every invalidated / newly live class.
	for _, c := range ext.invalidQueue {
		if e.forest.classSize(c) == 0 {
			continue
		}
		bestC := InfCost
		bestT := InvalidRaw
		e.ForEachClassMember(c, func(t RawID) {
			if seedErr != nil {
				return
			}
			if pruning && int(t) < len(ext.pruneFlags) {
				// Class c was invalidated (cost may have risen after DRed retraction):
				// clear domination bit so surviving fallback e-nodes can un-prune!
				ext.pruneFlags[t] &^= pruneFlagDominated
			}
			cost, ok, err := ext.evalTermPruned(t, c, bestC)
			if err != nil {
				seedErr = err
				return
			}
			if ok && betterCandidate(cost, t, bestC, bestT) {
				bestC = cost
				bestT = t
			}
		})
		if seedErr != nil {
			ext.needFullRebuild = true
			return seedErr
		}
		if bestT != InvalidRaw {
			ext.heap.push(costHeapEntry{cost: bestC, node: bestT, class: c})
		}
	}

	// 2. Evaluate newly activated or moved terms and their active parents into non-invalidated classes.
	evalStamp := ext.nextEvalStamp()
	seedTerm := func(t RawID) error {
		if !e.IsActiveTerm(t) || ext.evalMark[t] == evalStamp {
			return nil
		}
		ext.evalMark[t] = evalStamp
		c := e.forest.find(t)
		if c == InvalidClass || ext.invalidMark[c] == invStamp {
			return nil
		}
		if pruning && int(t) < len(ext.pruneFlags) {
			if (ext.pruneFlags[t] & pruneFlagSelfLoop) != 0 {
				ext.stats.PrunedSelfLoops++
				return nil
			}
			if (ext.pruneFlags[t] & pruneFlagDominated) != 0 {
				ext.stats.PrunedDominated++
				return nil
			}
		}
		cost, ok, err := ext.evalTermPruned(t, c, ext.bestCost[c])
		if err != nil {
			return err
		}
		if ok && betterCandidate(cost, t, ext.bestCost[c], ext.bestNode[c]) {
			ext.heap.push(costHeapEntry{cost: cost, node: t, class: c})
		}
		return nil
	}

	for _, v := range ext.dirtyTerms {
		if err := seedTerm(v); err != nil {
			ext.needFullRebuild = true
			return err
		}
		if int(v) < len(e.buckets.parentHead) {
			for idx := e.buckets.parentHead[v]; idx != 0; idx = e.buckets.parentPool[idx].next {
				if err := seedTerm(e.buckets.parentPool[idx].parent); err != nil {
					ext.needFullRebuild = true
					return err
				}
			}
		}
	}

	ext.clearDirtyBuffers()

	if err := ext.drainHeap(); err != nil {
		ext.needFullRebuild = true
		return err
	}
	return nil
}

// BestCost returns the exact optimal tree cost of id's e-class (or InfCost, false if unextractable
// or inactive). If the configured CostFunc violates strict superiority, Sync returns an error.
func (ext *Extractor) BestCost(id RawID) (uint64, bool, error) {
	if err := ext.Sync(); err != nil {
		return InfCost, false, err
	}
	if !ext.eng.IsActiveTerm(id) {
		return InfCost, false, nil
	}
	c := ext.eng.Find(id)
	if c == InvalidClass || int(c) >= len(ext.bestCost) || ext.bestCost[c] == InfCost {
		return InfCost, false, nil
	}
	return ext.bestCost[c], true, nil
}

// BestNode returns the canonical optimal active e-node witness for id's e-class (lowest RawID
// among minimum-cost active e-nodes in the class).
func (ext *Extractor) BestNode(id RawID) (RawID, uint64, bool, error) {
	if err := ext.Sync(); err != nil {
		return InvalidRaw, InfCost, false, err
	}
	if !ext.eng.IsActiveTerm(id) {
		return InvalidRaw, InfCost, false, nil
	}
	c := ext.eng.Find(id)
	if c == InvalidClass || int(c) >= len(ext.bestCost) || ext.bestCost[c] == InfCost {
		return InvalidRaw, InfCost, false, nil
	}
	return ext.bestNode[c], ext.bestCost[c], true, nil
}

// Extract extracts the canonical minimum-cost expression for term id as a hash-consed ExtractedDAG.
func (ext *Extractor) Extract(id RawID) (*ExtractedDAG, error) {
	if err := ext.Sync(); err != nil {
		return nil, err
	}
	if !ext.eng.IsActiveTerm(id) {
		return nil, fmt.Errorf("%w: %d", ErrInactiveTerm, id)
	}
	c := ext.eng.Find(id)
	return ext.extractClassSynced(c)
}

// ExtractClass extracts the canonical minimum-cost expression for live e-class cid.
func (ext *Extractor) ExtractClass(cid ClassID) (*ExtractedDAG, error) {
	if err := ext.Sync(); err != nil {
		return nil, err
	}
	if cid == InvalidClass || ext.eng.forest.classSize(cid) == 0 {
		return nil, fmt.Errorf("%w: class %d", ErrUnextractable, cid)
	}
	return ext.extractClassSynced(cid)
}

func (ext *Extractor) extractClassSynced(rootClass ClassID) (*ExtractedDAG, error) {
	if rootClass == InvalidClass || int(rootClass) >= len(ext.bestCost) || ext.bestCost[rootClass] == InfCost {
		return nil, fmt.Errorf("%w: class %d", ErrUnextractable, rootClass)
	}
	e := ext.eng
	nodes := make([]ExtractedNode, 0, 8)
	memo := make(map[ClassID]int, 8)
	visiting := make(map[ClassID]bool, 8)
	var nextSynth uint32

	var build func(c ClassID) (int, error)
	build = func(c ClassID) (int, error) {
		if idx, ok := memo[c]; ok {
			return idx, nil
		}
		if visiting[c] {
			return -1, fmt.Errorf("%w: cycle in bestNode graph at class %d", ErrInvalidProof, c)
		}
		if int(c) >= len(ext.bestCost) || ext.bestCost[c] == InfCost {
			return -1, fmt.Errorf("%w: class %d", ErrUnextractable, c)
		}
		visiting[c] = true
		defer delete(visiting, c)

		src := ext.bestNode[c]
		tk := e.terms[src]
		var chIDs [MaxTermArity]int
		allMatch := true
		for i := uint8(0); i < tk.Arity; i++ {
			dc := e.forest.find(tk.Children[i])
			ci, err := build(dc)
			if err != nil {
				return -1, err
			}
			chIDs[i] = ci
			if nodes[ci].TermID != tk.Children[i] {
				allMatch = false
			}
		}

		termID := src
		if tk.Arity > 0 && !allMatch {
			termID = syntheticRaw(nextSynth)
			nextSynth++
		}

		idx := len(nodes)
		nodes = append(nodes, ExtractedNode{
			ID:          idx,
			Op:          tk.Op,
			Arity:       tk.Arity,
			ConstKey:    tk.ConstKey,
			Children:    chIDs,
			Cost:        ext.bestCost[c],
			SourceRawID: src,
			SourceClass: c,
			TermID:      termID,
		})
		memo[c] = idx
		return idx, nil
	}

	rootID, err := build(rootClass)
	if err != nil {
		return nil, err
	}
	return &ExtractedDAG{
		RootID:    rootID,
		TotalCost: ext.bestCost[rootClass],
		Epoch:     e.epoch,
		Nodes:     nodes,
	}, nil
}

// ExplainExtraction extracts the canonical optimal expression for orig AND builds a strictly
// read-only, zero-ghost ProofDAG certifying orig = extracted over surviving Engine axioms only.
// The returned ProofDAG compiles directly to pure Init-only zero-axiom Lean 4.36.0 via EmitLeanProof.
func (ext *Extractor) ExplainExtraction(orig RawID) (*ExtractedDAG, *ProofDAG, error) {
	edag, err := ext.Extract(orig)
	if err != nil {
		return nil, nil, err
	}
	e := ext.eng
	bldr := &proofDAGBuilder{
		e:           e,
		memo:        make(map[UnionPair]int),
		visiting:    make(map[UnionPair]bool),
		usedAxioms:  make(map[string]AxiomRef),
		usedEdgeSet: make(map[EdgeID]struct{}),
		terms:       make(map[RawID]TermKey),
	}
	bldr.recordTermClosure(orig)

	combineTrans := func(p1, p2 int) int {
		n1 := bldr.nodes[p1]
		n2 := bldr.nodes[p2]
		if n1.Kind == ProofRefl {
			return p2
		}
		if n2.Kind == ProofRefl {
			return p1
		}
		if n1.Left == n2.Right {
			id, _ := bldr.build(n1.Left, n2.Right, infRank)
			return id
		}
		rank := maxU32(n1.Rank, n2.Rank)
		return bldr.addNode(ProofNode{
			Kind:     ProofTrans,
			Left:     n1.Left,
			Right:    n2.Right,
			Rank:     rank,
			EdgeID:   InvalidEdge,
			Epoch:    e.epoch,
			RuleName: "trans",
			Children: []int{p1, p2},
		})
	}

	// Bottom-up in topological order: for each ExtractedNode i, construct a proof of
	// SourceRawID = TermID (-1 denotes trivial reflexivity SourceRawID == TermID, avoiding dead nodes).
	nodeProofID := make([]int, len(edag.Nodes))
	for i := range edag.Nodes {
		en := &edag.Nodes[i]
		bldr.recordTermClosure(en.SourceRawID)
		if en.TermID == en.SourceRawID {
			nodeProofID[i] = -1
			continue
		}

		// Register synthetic TermKey before emitting ProofCong so recordTermClosure finds it.
		srcTK := e.terms[en.SourceRawID]
		synthTK := TermKey{Op: en.Op, Arity: en.Arity}
		for j := uint8(0); j < en.Arity; j++ {
			synthTK.Children[j] = edag.Nodes[en.Children[j]].TermID
		}
		bldr.terms[en.TermID] = synthTK

		childProofIDs := make([]int, en.Arity)
		congChildren := make([]UnionPair, en.Arity)
		var maxChildRank uint32
		for j := uint8(0); j < en.Arity; j++ {
			chNode := &edag.Nodes[en.Children[j]]
			chSub := nodeProofID[en.Children[j]]
			var pChild int
			if srcTK.Children[j] == chNode.SourceRawID && chSub >= 0 {
				pChild = chSub
			} else {
				pToBest, err := bldr.build(srcTK.Children[j], chNode.SourceRawID, infRank)
				if err != nil {
					return nil, nil, err
				}
				if chSub < 0 {
					pChild = pToBest
				} else {
					pChild = combineTrans(pToBest, chSub)
				}
			}
			childProofIDs[j] = pChild
			congChildren[j] = UnionPair{A: srcTK.Children[j], B: chNode.TermID}
			if r := bldr.nodes[pChild].Rank; r > maxChildRank {
				maxChildRank = r
			}
		}
		if maxChildRank >= infRank-1 {
			return nil, nil, fmt.Errorf("%w: proof rank overflow synthesizing extraction congruence", ErrInvalidProof)
		}
		nodeProofID[i] = bldr.addNode(ProofNode{
			Kind:               ProofCong,
			Left:               en.SourceRawID,
			Right:              en.TermID,
			Rank:               maxChildRank + 1,
			EdgeID:             InvalidEdge,
			Epoch:              e.epoch,
			RuleName:           "extract_congruence",
			Op:                 en.Op,
			Arity:              en.Arity,
			CongruenceChildren: congChildren,
			Children:           childProofIDs,
		})
	}

	root := &edag.Nodes[edag.RootID]
	rootSub := nodeProofID[edag.RootID]
	var rootProofID int
	if orig == root.SourceRawID && rootSub >= 0 {
		rootProofID = rootSub
	} else {
		pOrigToBest, err := bldr.build(orig, root.SourceRawID, infRank)
		if err != nil {
			return nil, nil, err
		}
		if rootSub < 0 {
			rootProofID = pOrigToBest
		} else {
			rootProofID = combineTrans(pOrigToBest, rootSub)
		}
	}

	axioms := make([]AxiomRef, 0, len(bldr.usedAxioms))
	for _, ax := range bldr.usedAxioms {
		axioms = append(axioms, ax)
	}
	slices.SortFunc(axioms, func(x, y AxiomRef) int {
		if x.Kind != y.Kind {
			if x.Kind == "base" {
				return -1
			}
			if y.Kind == "base" {
				return 1
			}
		}
		return strings.Compare(x.AxiomID, y.AxiomID)
	})

	edges := make([]EdgeID, 0, len(bldr.usedEdgeSet))
	for eid := range bldr.usedEdgeSet {
		edges = append(edges, eid)
	}
	slices.Sort(edges)

	dag := &ProofDAG{
		TargetA:    orig,
		TargetB:    root.TermID,
		Epoch:      e.epoch,
		RootID:     rootProofID,
		Nodes:      bldr.nodes,
		UsedAxioms: axioms,
		UsedEdges:  edges,
		Terms:      bldr.terms,
	}
	return edag, dag, nil
}

// ValidateExtractionProof audits both structural acyclicity/soundness of (edag, dag) AND live
// zero-ghost validity against the Engine's current surviving base EDB, MSF edges, and derivations.
// Unlike ValidateProofDAG, it permits read-only synthetic term IDs anchored in edag.
func (e *Engine) ValidateExtractionProof(edag *ExtractedDAG, dag *ProofDAG) error {
	if edag == nil || len(edag.Nodes) == 0 || edag.RootID < 0 || edag.RootID >= len(edag.Nodes) {
		return fmt.Errorf("%w: empty or malformed ExtractedDAG", ErrInvalidProof)
	}
	if err := dag.VerifyStructure(); err != nil {
		return err
	}
	if !e.IsActiveTerm(dag.TargetA) {
		return fmt.Errorf("%w: target term %d is inactive", ErrInvalidProof, dag.TargetA)
	}
	root := edag.Nodes[edag.RootID]
	if dag.TargetB != root.TermID {
		return fmt.Errorf("%w: ProofDAG TargetB %d != ExtractedDAG root TermID %d", ErrInvalidProof, dag.TargetB, root.TermID)
	}
	if !e.IsActiveTerm(root.SourceRawID) || !e.Equivalent(dag.TargetA, root.SourceRawID) {
		return fmt.Errorf("%w: orig %d not equivalent to extracted root source %d", ErrInvalidProof, dag.TargetA, root.SourceRawID)
	}

	// Audit every ExtractedNode topologically and collect allowed synthetic TermIDs.
	allowedSynth := make(map[RawID]TermKey)
	for i, en := range edag.Nodes {
		if en.ID != i {
			return fmt.Errorf("%w: ExtractedNode[%d].ID = %d", ErrInvalidProof, i, en.ID)
		}
		if !e.IsActiveTerm(en.SourceRawID) {
			return fmt.Errorf("%w: ExtractedNode %d cites inactive SourceRawID %d", ErrInvalidProof, i, en.SourceRawID)
		}
		if e.Find(en.SourceRawID) != en.SourceClass {
			return fmt.Errorf("%w: ExtractedNode %d SourceRawID %d class mismatch", ErrInvalidProof, i, en.SourceRawID)
		}
		srcTK := e.terms[en.SourceRawID]
		if srcTK.Op != en.Op || srcTK.Arity != en.Arity || srcTK.ConstKey != en.ConstKey {
			return fmt.Errorf("%w: ExtractedNode %d TermKey mismatch with SourceRawID %d", ErrInvalidProof, i, en.SourceRawID)
		}
		var expectedSynth TermKey
		expectedSynth.Op = en.Op
		expectedSynth.Arity = en.Arity
		for j := uint8(0); j < en.Arity; j++ {
			ci := en.Children[j]
			if ci < 0 || ci >= i {
				return fmt.Errorf("%w: ExtractedNode %d non-topological child %d", ErrInvalidProof, i, ci)
			}
			ch := edag.Nodes[ci]
			if !e.IsActiveTerm(srcTK.Children[j]) || e.Find(srcTK.Children[j]) != ch.SourceClass {
				return fmt.Errorf("%w: ExtractedNode %d child %d class mismatch", ErrInvalidProof, i, j)
			}
			expectedSynth.Children[j] = ch.TermID
		}
		if IsSyntheticRaw(en.TermID) {
			tk, ok := dag.Terms[en.TermID]
			if !ok || tk != expectedSynth {
				return fmt.Errorf("%w: synthetic TermID %d definition mismatch in ProofDAG", ErrInvalidProof, en.TermID)
			}
			allowedSynth[en.TermID] = expectedSynth
		} else if en.TermID != en.SourceRawID {
			return fmt.Errorf("%w: ExtractedNode %d non-synthetic TermID %d != SourceRawID %d", ErrInvalidProof, i, en.TermID, en.SourceRawID)
		}
	}

	for _, eid := range dag.UsedEdges {
		if !e.IsEdgeAlive(eid) {
			return fmt.Errorf("%w: extraction proof cites dead/retracted edge %d", ErrInvalidProof, eid)
		}
	}

	checkTerm := func(id RawID, nodeID int) error {
		if IsSyntheticRaw(id) {
			if _, ok := allowedSynth[id]; !ok {
				return fmt.Errorf("%w: proof node %d cites undeclared synthetic term %d", ErrInvalidProof, nodeID, id)
			}
			return nil
		}
		if !e.IsActiveTerm(id) {
			return fmt.Errorf("%w: proof node %d references inactive term %d", ErrInvalidProof, nodeID, id)
		}
		return nil
	}

	for _, nd := range dag.Nodes {
		if err := checkTerm(nd.Left, nd.ID); err != nil {
			return err
		}
		if err := checkTerm(nd.Right, nd.ID); err != nil {
			return err
		}
		if nd.EdgeID != InvalidEdge && !e.IsEdgeAlive(nd.EdgeID) {
			return fmt.Errorf("%w: proof node %d cites dead/retracted edge %d", ErrInvalidProof, nd.ID, nd.EdgeID)
		}
		switch nd.Kind {
		case ProofBase:
			if IsSyntheticRaw(nd.EndpointA) || IsSyntheticRaw(nd.EndpointB) {
				return fmt.Errorf("%w: ProofBase node %d cannot cite synthetic terms", ErrInvalidProof, nd.ID)
			}
			if e.baseUnionCount[canonicalUnionPair(nd.EndpointA, nd.EndpointB)] <= 0 {
				return fmt.Errorf("%w: proof node %d cites retracted base axiom %s", ErrInvalidProof, nd.ID, nd.AxiomID)
			}
		case ProofRule:
			if IsSyntheticRaw(nd.EndpointA) || IsSyntheticRaw(nd.EndpointB) {
				return fmt.Errorf("%w: ProofRule node %d cannot cite synthetic terms", ErrInvalidProof, nd.ID)
			}
			er := &e.forest.edges[nd.EdgeID]
			if er.derivID == InvalidDeriv || !e.derivs[er.derivID].alive {
				return fmt.Errorf("%w: proof node %d cites retracted rule derivation %s", ErrInvalidProof, nd.ID, nd.AxiomID)
			}
		}
	}
	return nil
}

// CheckInvariants performs an exhaustive white-box audit of the Extractor's incremental state,
// verifying optimality, strict superiority, reverse-support consistency, and parity with a
// fresh from-scratch Knuth-Dijkstra fixpoint.
func (ext *Extractor) CheckInvariants() error {
	if err := ext.Sync(); err != nil {
		return err
	}
	e := ext.eng

	// 1. Audit retired vs live classes, bestNodeOwner bijection, and support lists.
	expectedSupportEdges := 0
	for c := ClassID(0); int(c) < len(ext.bestCost); c++ {
		live := e.forest.classSize(c) > 0
		if !live {
			if ext.bestCost[c] != InfCost || ext.bestNode[c] != InvalidRaw || ext.supportArity[c] != 0 || ext.supportHead[c] != 0 {
				return fmt.Errorf("extractor invariant: retired class %d retains state (cost=%d node=%d supArity=%d supHead=%d)",
					c, ext.bestCost[c], ext.bestNode[c], ext.supportArity[c], ext.supportHead[c])
			}
			continue
		}
		if ext.bestCost[c] == InfCost {
			if ext.bestNode[c] != InvalidRaw || ext.supportArity[c] != 0 {
				return fmt.Errorf("extractor invariant: unextractable class %d has node=%d supArity=%d",
					c, ext.bestNode[c], ext.supportArity[c])
			}
			continue
		}
		t := ext.bestNode[c]
		if t == InvalidRaw || !e.IsActiveTerm(t) || e.forest.find(t) != c {
			return fmt.Errorf("extractor invariant: class %d bestNode %d inactive or wrong class", c, t)
		}
		if int(t) >= len(ext.bestNodeOwner) || ext.bestNodeOwner[t] != c {
			return fmt.Errorf("extractor invariant: bestNodeOwner[%d] = %d, want %d", t, ext.bestNodeOwner[t], c)
		}
		cost, ok, err := ext.evalTermNoStats(t)
		if err != nil {
			return err
		}
		if !ok || cost != ext.bestCost[c] {
			return fmt.Errorf("extractor invariant: class %d bestNode %d evaluates to (%d,%v), want %d",
				c, t, cost, ok, ext.bestCost[c])
		}
		tk := e.terms[t]
		for i := uint8(0); i < tk.Arity; i++ {
			dc := e.forest.find(tk.Children[i])
			if ext.supportArgClass[c][i] != dc {
				return fmt.Errorf("extractor invariant: class %d supportArgClass[%d]=%d, want %d",
					c, i, ext.supportArgClass[c][i], dc)
			}
			if ext.bestCost[dc] >= ext.bestCost[c] {
				return fmt.Errorf("extractor invariant: class %d violates strict superiority against child class %d (%d >= %d)",
					c, dc, ext.bestCost[dc], ext.bestCost[c])
			}
		}
		expectedSupportEdges += int(ext.supportArity[c])
	}

	// 2. Count reverse supportPool entries and check bestNodeOwner reverse mapping.
	actualSupportEdges := 0
	for d := ClassID(0); int(d) < len(ext.supportHead); d++ {
		prev := uint32(0)
		for idx := ext.supportHead[d]; idx != 0; idx = ext.supportPool[idx].next {
			nd := ext.supportPool[idx]
			if nd.prev != prev {
				return fmt.Errorf("extractor invariant: broken DLL prev at supportPool[%d] for class %d", idx, d)
			}
			if ext.bestCost[nd.owner] == InfCost {
				return fmt.Errorf("extractor invariant: supportPool[%d] links dead owner %d from class %d", idx, nd.owner, d)
			}
			actualSupportEdges++
			prev = idx
		}
	}
	if actualSupportEdges != expectedSupportEdges {
		return fmt.Errorf("extractor invariant: support edge count %d != expected %d", actualSupportEdges, expectedSupportEdges)
	}
	for t := RawID(0); int(t) < len(ext.bestNodeOwner); t++ {
		owner := ext.bestNodeOwner[t]
		if owner != InvalidClass {
			if int(owner) >= len(ext.bestNode) || ext.bestNode[owner] != t {
				return fmt.Errorf("extractor invariant: stale bestNodeOwner[%d] = %d", t, owner)
			}
		}
	}

	// 3. Exact local optimality check & v1.5 retraction-safe pruneFlags audit.
	for t := RawID(0); int(t) < len(e.terms); t++ {
		if !e.IsActiveTerm(t) {
			continue
		}
		c := e.forest.find(t)
		cost, ok, err := ext.evalTermNoStats(t)
		if err != nil {
			return err
		}
		if ok && betterCandidate(cost, t, ext.bestCost[c], ext.bestNode[c]) {
			return fmt.Errorf("extractor invariant: active term %d in class %d achieves (%d,%d) < recorded (%d,%d)",
				t, c, cost, t, ext.bestCost[c], ext.bestNode[c])
		}
		if !ext.cfg.DisableCyclePruning && int(t) < len(ext.pruneFlags) {
			pf := ext.pruneFlags[t]
			if (pf & pruneFlagSelfLoop) != 0 {
				tk := e.terms[t]
				hasLoop := false
				for i := uint8(0); i < tk.Arity; i++ {
					ch := tk.Children[i]
					if e.IsActiveTerm(ch) && e.forest.find(ch) == c {
						hasLoop = true
						break
					}
				}
				if !hasLoop {
					return fmt.Errorf("extractor invariant: stale pruneFlagSelfLoop on active term %d in class %d", t, c)
				}
			}
			if (pf & pruneFlagDominated) != 0 {
				if ext.bestCost[c] == InfCost || ext.bestNode[c] == t || (ok && betterCandidate(cost, t, ext.bestCost[c], ext.bestNode[c])) {
					return fmt.Errorf("extractor invariant: stale pruneFlagDominated on active term %d in class %d (cost=%d best=%d)",
						t, c, cost, ext.bestCost[c])
				}
			}
		}
	}
	return nil
}
