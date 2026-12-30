package egglog

import (
	"errors"
	"fmt"
	"slices"
)

// ErrEclearMaintainerClosed is returned when querying an EclearMaintainer after Close().
var ErrEclearMaintainerClosed = errors.New("egglog: eclear maintainer is closed")

// EclearConfig configures an attached dynamic DRed-Eclear maintainer.
type EclearConfig struct {
	// CircuitBreakerFrac triggers a clean full reachable Eclear rebuild when the fraction
	// of dirty/revived edges exceeds this threshold (default 0.35; <0 disables).
	CircuitBreakerFrac float64
}

func normalizeEclearConfig(cfg EclearConfig) EclearConfig {
	if cfg.CircuitBreakerFrac == 0 {
		cfg.CircuitBreakerFrac = 0.35
	}
	return cfg
}

// EclearMaintainerStats exposes operational telemetry for incremental + decremental Eclear.
type EclearMaintainerStats struct {
	SyncCalls              uint64
	NoOpSyncs              uint64
	IrrelevantSkips        uint64
	PureShrinkSyncs        uint64
	PrunedOnlyDeactSkips   uint64
	SelfLoopActivateSkips  uint64
	RevivalConeSyncs       uint64
	FullRebuilds           uint64
	CircuitBreakerRebuilds uint64
	RevivedEdges           uint64
	CachedCSRExtracts      uint64
	RebuiltCSRExtracts     uint64
}

type eclearSplitPair struct {
	large ClassID
	small ClassID
}

// EclearMaintainer maintains the exact 4-rule Eclear pruned B-hypergraph (arXiv:2612.04180)
// rooted at `root`'s live canonical e-class incrementally and decrementally across arbitrary
// Engine activations, deactivations, merges, and DRed splits.
//
// Soundness rests on the Knaster-Tarski Eclear Sandwich Theorem:
//
//	eclearPrune(r, G') ⊆ C ⊆ G'  ==>  eclearPrune(r, C) = eclearPrune(r, G')
//
// Every Sync() produces a SurvivingTerms slice bit-identical to batch Engine.EclearPrune(rootClass).
type EclearMaintainer struct {
	eng    *Engine
	root   RawID
	cfg    EclearConfig
	stats  EclearMaintainerStats
	closed bool

	// Synced snapshot state.
	rootClass      ClassID
	epoch          uint64
	lastInputNodes int
	lastStats      EclearPruneStats

	surviving         []RawID
	survivingMark     []uint8  // indexed by RawID: 1 iff in surviving
	survivingChildRef []uint32 // indexed by RawID: # of surviving terms with raw child == t

	// Downward-closed reachability cone of rootClass in G at last sync (conservative superset
	// during Tier-2 shrinks; exact after Tier-3 / rebuildFull).
	fullReachable     []uint32 // stamp-marked per ClassID
	fullReachStamp    uint32
	fullReachCount    int
	hasSyncedSnapshot bool

	// Pending Engine delta flags and buffers since last Sync().
	needFullRebuild   bool
	hasPendingDelta   bool
	touchActivate     bool
	touchDeactivate   bool
	touchMerge        bool
	touchSplit        bool
	dirtyActivated    []RawID
	dirtyDeactivated  []RawID
	dirtyClasses      []ClassID
	splitPairs        []eclearSplitPair
	mergeSmallMembers []RawID
	mergeFullIntoFull bool
	dirtyActMark      []uint32
	dirtyActStamp     uint32
	dirtyDeactMark    []uint32
	dirtyDeactStamp   uint32
	dirtyClassMark    []uint32
	dirtyClassStamp   uint32

	// Reusable dense-compaction and BFS scratch buffers.
	denseID       []int // indexed by ClassID -> dense vertex index (-1 if unmapped)
	denseSeen     []uint32
	denseStamp    uint32
	bfsQueue      []ClassID
	compactBuf    []eclearCompactEdge
	compactNext   []eclearCompactEdge
	reviveScratch []RawID

	// Cached CSR reverse-adjacency strictly over `surviving` for fast repeated Extract(costFn).
	csrValid    bool
	csrNumClass int
	csrOff      []int
	csrAdj      []RawID
	csrLeaves   []RawID
	extBestCost []uint64
	extBestNode []RawID
	extMemo     []int
	extVisiting []bool
	extHeap     costMinHeap
}

// NewEclearMaintainer attaches an incremental + decremental Eclear maintainer rooted at `root`
// to Engine `e`. The initial Eclear pass is deferred lazily until the first Sync() or query.
func NewEclearMaintainer(e *Engine, root RawID, cfg EclearConfig) *EclearMaintainer {
	m := &EclearMaintainer{
		eng:             e,
		root:            root,
		cfg:             normalizeEclearConfig(cfg),
		rootClass:       InvalidClass,
		needFullRebuild: true,
		fullReachStamp:  1,
		dirtyActStamp:   1,
		dirtyDeactStamp: 1,
		dirtyClassStamp: 1,
		denseStamp:      1,
	}
	e.attachEclearMaintainer(m)
	return m
}

// Close detaches the EclearMaintainer from its Engine and releases scratch buffers.
func (m *EclearMaintainer) Close() {
	if m.closed {
		return
	}
	m.closed = true
	if m.eng != nil {
		m.eng.detachEclearMaintainer(m)
	}
	m.surviving = nil
	m.dirtyActivated = nil
	m.dirtyDeactivated = nil
	m.dirtyClasses = nil
	m.bfsQueue = nil
	m.compactBuf = nil
	m.compactNext = nil
	m.csrAdj = nil
	m.csrOff = nil
	m.csrLeaves = nil
	m.extHeap.items = nil
}

// Stats returns a snapshot of the EclearMaintainer's incremental telemetry counters.
func (m *EclearMaintainer) Stats() EclearMaintainerStats {
	return m.stats
}

// --- Engine attachment & zero-overhead delta hooks ---

func (e *Engine) attachEclearMaintainer(m *EclearMaintainer) {
	e.eclearMaintainers = append(e.eclearMaintainers, m)
}

func (e *Engine) detachEclearMaintainer(m *EclearMaintainer) {
	for i, cur := range e.eclearMaintainers {
		if cur == m {
			last := len(e.eclearMaintainers) - 1
			e.eclearMaintainers[i] = e.eclearMaintainers[last]
			e.eclearMaintainers[last] = nil
			e.eclearMaintainers = e.eclearMaintainers[:last]
			return
		}
	}
}

func (e *Engine) notifyEclearReset() {
	for _, m := range e.eclearMaintainers {
		m.needFullRebuild = true
		m.hasSyncedSnapshot = false
		m.csrValid = false
		m.clearDeltaBuffers()
	}
}

func (e *Engine) notifyEclearTermActivate(t RawID, cid ClassID) {
	for _, m := range e.eclearMaintainers {
		if m.needFullRebuild {
			continue
		}
		m.hasPendingDelta = true
		m.markDirtyActivated(t)
		m.markDirtyClass(cid)
		if t == m.root || m.isClassFullReachable(cid) {
			m.touchActivate = true
		} else if int(t) < len(e.buckets.parentHead) {
			for idx := e.buckets.parentHead[t]; idx != 0; idx = e.buckets.parentPool[idx].next {
				p := e.buckets.parentPool[idx].parent
				if e.IsActiveTerm(p) {
					if pc := e.forest.find(p); m.isClassFullReachable(pc) {
						m.touchActivate = true
						break
					}
				}
			}
		}
	}
}

func (e *Engine) notifyEclearTermDeactivate(t RawID) {
	for _, m := range e.eclearMaintainers {
		if m.needFullRebuild {
			continue
		}
		m.hasPendingDelta = true
		m.markDirtyDeactivated(t)
		if t == m.root || m.isSurvivingOrChild(t) {
			m.touchDeactivate = true
		} else if cid := e.forest.find(t); m.isClassFullReachable(cid) {
			m.touchDeactivate = true
		}
	}
}

func (e *Engine) notifyEclearSplit(largeC, smallC ClassID, smallMembers []RawID) {
	for _, m := range e.eclearMaintainers {
		if m.needFullRebuild {
			continue
		}
		m.hasPendingDelta = true
		m.markDirtyClass(largeC)
		m.markDirtyClass(smallC)
		touched := m.isClassFullReachable(largeC) || m.isClassFullReachable(smallC)
		if !touched {
			for _, v := range smallMembers {
				if v == m.root || m.isSurvivingOrChild(v) {
					touched = true
					break
				}
			}
		}
		if touched {
			m.touchSplit = true
			m.splitPairs = append(m.splitPairs, eclearSplitPair{large: largeC, small: smallC})
			// Propagate reachability to smallC immediately so any chained Split/Merge/Activate
			// on smallC within the same Engine batch is also tracked as touching fullReachable!
			if smallC != InvalidClass {
				m.ensureClassSlots(int(smallC) + 1)
				if m.fullReachable[smallC] != m.fullReachStamp {
					m.fullReachable[smallC] = m.fullReachStamp
					m.fullReachCount++
				}
			}
		}
	}
}

func (e *Engine) notifyEclearMerge(keptC, dropC ClassID, smallMembers []RawID) {
	for _, m := range e.eclearMaintainers {
		if m.needFullRebuild {
			continue
		}
		m.hasPendingDelta = true
		m.markDirtyClass(keptC)
		m.markDirtyClass(dropC)
		keptReach := m.isClassFullReachable(keptC)
		dropReach := m.isClassFullReachable(dropC)
		if keptReach || dropReach {
			m.touchMerge = true
			if dropReach {
				// Propagate reachability to keptC immediately so chained edits on keptC
				// within the same Engine batch are tracked.
				if !keptReach && keptC != InvalidClass {
					m.ensureClassSlots(int(keptC) + 1)
					m.fullReachable[keptC] = m.fullReachStamp
					m.fullReachCount++
				}
				m.mergeFullIntoFull = true
			} else {
				m.mergeSmallMembers = append(m.mergeSmallMembers, smallMembers...)
			}
		}
	}
}

// --- Internal slot & stamp helpers ---

func (m *EclearMaintainer) isClassFullReachable(c ClassID) bool {
	return c != InvalidClass && int(c) < len(m.fullReachable) && m.fullReachable[c] == m.fullReachStamp
}

func (m *EclearMaintainer) isSurvivingOrChild(t RawID) bool {
	if int(t) < len(m.survivingMark) && m.survivingMark[t] != 0 {
		return true
	}
	return int(t) < len(m.survivingChildRef) && m.survivingChildRef[t] > 0
}

func (m *EclearMaintainer) ensureClassSlots(n int) {
	if n <= len(m.fullReachable) {
		return
	}
	m.fullReachable = growSlice(m.fullReachable, n)
	m.dirtyClassMark = growSlice(m.dirtyClassMark, n)
	m.denseID = growSlice(m.denseID, n)
	m.denseSeen = growSlice(m.denseSeen, n)
}

func (m *EclearMaintainer) ensureTermSlots(n int) {
	if n <= len(m.survivingMark) {
		return
	}
	m.survivingMark = growSlice(m.survivingMark, n)
	m.survivingChildRef = growSlice(m.survivingChildRef, n)
	m.dirtyActMark = growSlice(m.dirtyActMark, n)
	m.dirtyDeactMark = growSlice(m.dirtyDeactMark, n)
}

func (m *EclearMaintainer) nextFullReachStamp() uint32 {
	m.fullReachStamp++
	if m.fullReachStamp == 0 {
		clear(m.fullReachable)
		m.fullReachStamp = 1
	}
	m.fullReachCount = 0
	return m.fullReachStamp
}

func (m *EclearMaintainer) nextDenseStamp() uint32 {
	m.denseStamp++
	if m.denseStamp == 0 {
		clear(m.denseSeen)
		m.denseStamp = 1
	}
	return m.denseStamp
}

func (m *EclearMaintainer) markDirtyActivated(t RawID) {
	need := int(t) + 1
	if need > len(m.dirtyActMark) {
		m.dirtyActMark = growSlice(m.dirtyActMark, need)
	}
	if m.dirtyActMark[t] == m.dirtyActStamp {
		return
	}
	m.dirtyActMark[t] = m.dirtyActStamp
	m.dirtyActivated = append(m.dirtyActivated, t)
}

func (m *EclearMaintainer) markDirtyDeactivated(t RawID) {
	need := int(t) + 1
	if need > len(m.dirtyDeactMark) {
		m.dirtyDeactMark = growSlice(m.dirtyDeactMark, need)
	}
	if m.dirtyDeactMark[t] == m.dirtyDeactStamp {
		return
	}
	m.dirtyDeactMark[t] = m.dirtyDeactStamp
	m.dirtyDeactivated = append(m.dirtyDeactivated, t)
}

func (m *EclearMaintainer) markDirtyClass(c ClassID) {
	if c == InvalidClass {
		return
	}
	need := int(c) + 1
	if need > len(m.dirtyClassMark) {
		m.dirtyClassMark = growSlice(m.dirtyClassMark, need)
	}
	if m.dirtyClassMark[c] == m.dirtyClassStamp {
		return
	}
	m.dirtyClassMark[c] = m.dirtyClassStamp
	m.dirtyClasses = append(m.dirtyClasses, c)
}

func (m *EclearMaintainer) clearDeltaBuffers() {
	m.hasPendingDelta = false
	m.touchActivate = false
	m.touchDeactivate = false
	m.touchMerge = false
	m.touchSplit = false
	m.dirtyActivated = m.dirtyActivated[:0]
	m.dirtyDeactivated = m.dirtyDeactivated[:0]
	m.dirtyClasses = m.dirtyClasses[:0]
	m.splitPairs = m.splitPairs[:0]
	m.mergeSmallMembers = m.mergeSmallMembers[:0]
	m.mergeFullIntoFull = false

	m.dirtyActStamp++
	if m.dirtyActStamp == 0 {
		clear(m.dirtyActMark)
		m.dirtyActStamp = 1
	}
	m.dirtyDeactStamp++
	if m.dirtyDeactStamp == 0 {
		clear(m.dirtyDeactMark)
		m.dirtyDeactStamp = 1
	}
	m.dirtyClassStamp++
	if m.dirtyClassStamp == 0 {
		clear(m.dirtyClassMark)
		m.dirtyClassStamp = 1
	}
}

func (m *EclearMaintainer) clearSurvivingIndices() {
	e := m.eng
	for _, tid := range m.surviving {
		if int(tid) < len(m.survivingMark) {
			m.survivingMark[tid] = 0
		}
		if int(tid) < len(e.terms) {
			tk := e.terms[tid]
			for i := uint8(0); i < tk.Arity; i++ {
				ch := tk.Children[i]
				if int(ch) < len(m.survivingChildRef) && m.survivingChildRef[ch] > 0 {
					m.survivingChildRef[ch]--
				}
			}
		}
	}
	m.surviving = m.surviving[:0]
}

// installSurviving replaces m.surviving with the sorted compact fixpoint output and updates
// survivingMark / survivingChildRef / csrValid cleanly.
func (m *EclearMaintainer) installSurviving(cur []eclearCompactEdge) {
	e := m.eng
	m.ensureTermSlots(len(e.terms))

	// Extract sorted RawIDs and check whether the surviving set actually changed.
	m.reviveScratch = m.reviveScratch[:0]
	for i := range cur {
		m.reviveScratch = append(m.reviveScratch, RawID(cur[i].orig.ID))
	}
	slices.Sort(m.reviveScratch)

	if slices.Equal(m.surviving, m.reviveScratch) {
		return
	}

	m.clearSurvivingIndices()
	m.surviving = append(m.surviving[:0], m.reviveScratch...)
	for _, tid := range m.surviving {
		m.survivingMark[tid] = 1
		tk := e.terms[tid]
		for i := uint8(0); i < tk.Arity; i++ {
			ch := tk.Children[i]
			m.survivingChildRef[ch]++
		}
	}
	m.csrValid = false
}

// runEclearFixpoint executes the exact 4-rule Eclear fixpoint loop over dense compact edges
// `cur` with designated dense root `rootIdx` and vertex count `numVerts`.
func (m *EclearMaintainer) runEclearFixpoint(rootIdx, numVerts int, cur []eclearCompactEdge) ([]eclearCompactEdge, EclearPruneStats) {
	stats := EclearPruneStats{
		InputNodes: len(cur),
	}
	next := m.compactNext[:0]
	for len(cur) > 0 {
		headOff, headEdges := eclearBuildHeadCSR(numVerts, cur)
		prodGlobal := eclearComputeProductive(numVerts, cur)
		reachGlobal := eclearComputeReachable(numVerts, rootIdx, cur, headOff, headEdges)
		scc, numSCC := eclearComputeSCCs(numVerts, cur, headOff, headEdges)
		ctx := buildEclearSCCContext(numVerts, rootIdx, cur, reachGlobal, scc, numSCC)

		next = next[:0]
		for _, edge := range cur {
			if eclearHasSelfLoop(edge.head, edge.children) {
				stats.PrunedSelfLoops++
				continue
			}
			if !eclearProductiveCheck(cur, edge, headOff, headEdges, prodGlobal, ctx) {
				stats.PrunedNonProductive++
				continue
			}
			if !reachGlobal[edge.head] {
				stats.PrunedUnreachable++
				continue
			}
			if !eclearRootContextCheck(rootIdx, cur, edge, headOff, headEdges, ctx) {
				stats.PrunedRootContextCycles++
				continue
			}
			next = append(next, edge)
		}
		if len(next) == len(cur) {
			break
		}
		cur, next = next, cur
	}
	m.compactBuf = cur
	m.compactNext = next
	stats.SurvivingNodes = len(cur)
	return cur, stats
}

// rebuildReachable collects all active non-self-loop edges with active children downward-reachable
// from curRoot via Engine.ForEachClassMember BFS (never scanning unreachable islands or inactive
// tombstones in e.terms) and executes exact Eclear pruning.
func (m *EclearMaintainer) rebuildReachable(curRoot ClassID, isFullRebuild bool) {
	e := m.eng
	numClasses := int(e.forest.nextClass)
	m.ensureClassSlots(numClasses)
	m.ensureTermSlots(len(e.terms))

	if isFullRebuild {
		m.stats.FullRebuilds++
	} else {
		m.stats.RevivalConeSyncs++
	}

	reachStamp := m.nextFullReachStamp()
	dStamp := m.nextDenseStamp()
	nextDense := 0
	internDense := func(c ClassID) int {
		if m.denseSeen[c] == dStamp {
			return m.denseID[c]
		}
		id := nextDense
		nextDense++
		m.denseSeen[c] = dStamp
		m.denseID[c] = id
		return id
	}

	rootIdx := internDense(curRoot)
	m.fullReachable[curRoot] = reachStamp
	m.fullReachCount = 1
	m.bfsQueue = append(m.bfsQueue[:0], curRoot)
	cur := m.compactBuf[:0]
	skippedLoops := 0
	skippedDeadChild := 0

	for qh := 0; qh < len(m.bfsQueue); qh++ {
		c := m.bfsQueue[qh]
		headDense := internDense(c)
		e.ForEachClassMember(c, func(tid RawID) {
			if !e.IsActiveTerm(tid) {
				return
			}
			tk := e.terms[tid]
			if tk.Arity == 0 {
				cur = append(cur, eclearCompactEdge{
					orig: EclearEdge{ID: int(tid), Head: int(c), Weight: 1},
					head: headDense,
				})
				return
			}
			// Fast-reject live self-loops and inactive-child terms on the fly:
			// neither can ever survive Eclear fixpoint (noSelfLoop / productiveClass).
			var chClass [MaxTermArity]ClassID
			for i := uint8(0); i < tk.Arity; i++ {
				ch := tk.Children[i]
				if !e.IsActiveTerm(ch) {
					skippedDeadChild++
					return
				}
				dc := e.forest.find(ch)
				if dc == InvalidClass {
					skippedDeadChild++
					return
				}
				if dc == c {
					skippedLoops++
					return
				}
				chClass[i] = dc
			}
			chsDense := make([]int, tk.Arity)
			for i := uint8(0); i < tk.Arity; i++ {
				dc := chClass[i]
				chsDense[i] = internDense(dc)
				if m.fullReachable[dc] != reachStamp {
					m.fullReachable[dc] = reachStamp
					m.fullReachCount++
					m.bfsQueue = append(m.bfsQueue, dc)
				}
			}
			cur = append(cur, eclearCompactEdge{
				orig:     EclearEdge{ID: int(tid), Head: int(c), Weight: 1},
				head:     headDense,
				children: chsDense,
			})
		})
	}

	m.stats.RevivedEdges += uint64(len(cur))
	survived, fpStats := m.runEclearFixpoint(rootIdx, nextDense, cur)
	fpStats.InputNodes = e.liveTermCount
	fpStats.PrunedSelfLoops += skippedLoops
	fpStats.PrunedNonProductive += skippedDeadChild

	m.installSurviving(survived)
	m.csrValid = false
	m.rootClass = curRoot
	m.epoch = e.epoch
	m.lastInputNodes = e.liveTermCount
	m.lastStats = fpStats
	m.hasSyncedSnapshot = true
	m.needFullRebuild = false
	m.clearDeltaBuffers()
}

// pureShrinkSurviving executes Tier-2B Monotone Pure-Shrink strictly over `m.surviving \ D`
// (skipping all previously pruned cyclic/self-loop/unreachable e-nodes).
// Sound by Knaster-Tarski Sandwich: eclearPrune(r, eclearPrune(r, G) \ D) = eclearPrune(r, G \ D).
func (m *EclearMaintainer) pureShrinkSurviving(curRoot ClassID) {
	e := m.eng
	numClasses := int(e.forest.nextClass)
	m.ensureClassSlots(numClasses)
	m.stats.PureShrinkSyncs++

	dStamp := m.nextDenseStamp()
	nextDense := 0
	internDense := func(c ClassID) int {
		if m.denseSeen[c] == dStamp {
			return m.denseID[c]
		}
		id := nextDense
		nextDense++
		m.denseSeen[c] = dStamp
		m.denseID[c] = id
		return id
	}

	rootIdx := internDense(curRoot)
	cur := m.compactBuf[:0]
	for _, tid := range m.surviving {
		if !e.IsActiveTerm(tid) {
			continue
		}
		head := e.forest.find(tid)
		if head == InvalidClass {
			continue
		}
		tk := e.terms[tid]
		if tk.Arity == 0 {
			cur = append(cur, eclearCompactEdge{
				orig: EclearEdge{ID: int(tid), Head: int(head), Weight: 1},
				head: internDense(head),
			})
			continue
		}
		deadOrLoop := false
		var chClass [MaxTermArity]ClassID
		for i := uint8(0); i < tk.Arity; i++ {
			ch := tk.Children[i]
			if !e.IsActiveTerm(ch) {
				deadOrLoop = true
				break
			}
			dc := e.forest.find(ch)
			if dc == InvalidClass || dc == head {
				deadOrLoop = true
				break
			}
			chClass[i] = dc
		}
		if deadOrLoop {
			continue
		}
		chsDense := make([]int, tk.Arity)
		for i := uint8(0); i < tk.Arity; i++ {
			chsDense[i] = internDense(chClass[i])
		}
		cur = append(cur, eclearCompactEdge{
			orig:     EclearEdge{ID: int(tid), Head: int(head), Weight: 1},
			head:     internDense(head),
			children: chsDense,
		})
	}

	survived, fpStats := m.runEclearFixpoint(rootIdx, nextDense, cur)
	fpStats.InputNodes = e.liveTermCount
	m.installSurviving(survived)
	m.epoch = e.epoch
	m.lastInputNodes = e.liveTermCount
	m.lastStats = fpStats
	m.clearDeltaBuffers()
}

// Sync flushes all pending Engine mutations into the EclearMaintainer using the 3-tier
// Knaster-Tarski DRed-Eclear fast path (Irrelevance Skip -> Pure-Shrink -> Revival Cone).
func (m *EclearMaintainer) Sync() error {
	if m.closed {
		return ErrEclearMaintainerClosed
	}
	m.stats.SyncCalls++
	e := m.eng

	// Tier 0: Zero pending Engine mutations since last sync.
	if !m.needFullRebuild && !m.hasPendingDelta && m.hasSyncedSnapshot {
		m.stats.NoOpSyncs++
		return nil
	}

	// Handle inactive or unmapped root term cleanly.
	if int(m.root) >= len(e.terms) || !e.IsActiveTerm(m.root) {
		m.clearSurvivingIndices()
		m.csrValid = false
		m.rootClass = InvalidClass
		m.epoch = e.epoch
		m.lastInputNodes = e.liveTermCount
		m.lastStats = EclearPruneStats{InputNodes: e.liveTermCount}
		m.hasSyncedSnapshot = true
		m.needFullRebuild = false
		m.nextFullReachStamp()
		m.clearDeltaBuffers()
		return nil
	}

	curRoot := e.forest.find(m.root)
	if curRoot == InvalidClass || e.forest.classSize(curRoot) == 0 {
		m.clearSurvivingIndices()
		m.csrValid = false
		m.rootClass = InvalidClass
		m.epoch = e.epoch
		m.lastInputNodes = e.liveTermCount
		m.lastStats = EclearPruneStats{InputNodes: e.liveTermCount}
		m.hasSyncedSnapshot = true
		m.needFullRebuild = false
		m.nextFullReachStamp()
		m.clearDeltaBuffers()
		return nil
	}

	if m.needFullRebuild || !m.hasSyncedSnapshot || curRoot != m.rootClass {
		m.rebuildReachable(curRoot, true)
		return nil
	}

	// Tier 1: O(|Delta|) Irrelevance Skip — no pending delta touched rootClass's downward
	// reachability cone (fullReachable is downward-closed).
	if !m.touchActivate && !m.touchDeactivate && !m.touchMerge && !m.touchSplit {
		m.stats.IrrelevantSkips++
		m.epoch = e.epoch
		m.lastInputNodes = e.liveTermCount
		m.lastStats.InputNodes = e.liveTermCount
		m.clearDeltaBuffers()
		return nil
	}

	// Exact Dead-Peel Split-Forest Theorem: under pure splits + deactivations (no activations
	// or merges), the touched split pairs (largeC, smallC) form a forest whose connected
	// components correspond to original pre-batch e-classes. No two surviving active terms
	// were separated into distinct classes IFF every connected component of the split forest
	// retains at most ONE class with active terms at Sync() time.
	hasLiveSplit := false
	renamedClass := false
	if m.touchSplit && !m.touchActivate && !m.touchMerge {
		hasActiveInClass := func(c ClassID) bool {
			if c == InvalidClass || e.forest.classSize(c) == 0 {
				return false
			}
			found := false
			e.ForEachClassMember(c, func(v RawID) {
				if !found && e.IsActiveTerm(v) {
					found = true
				}
			})
			return found
		}
		if len(m.splitPairs) == 1 {
			sp := m.splitPairs[0]
			largeActive := hasActiveInClass(sp.large)
			smallActive := hasActiveInClass(sp.small)
			if largeActive && smallActive {
				hasLiveSplit = true
			} else if smallActive && !largeActive {
				renamedClass = true
			}
		} else {
			// Connected-component check over the small split forest (typically 2-8 pairs).
			idxOf := make(map[ClassID]int, len(m.splitPairs)*2)
			classes := make([]ClassID, 0, len(m.splitPairs)*2)
			parent := make([]int, 0, len(m.splitPairs)*2)
			internC := func(c ClassID) int {
				if idx, ok := idxOf[c]; ok {
					return idx
				}
				idx := len(classes)
				idxOf[c] = idx
				classes = append(classes, c)
				parent = append(parent, idx)
				return idx
			}
			var findC func(int) int
			findC = func(x int) int {
				for parent[x] != x {
					parent[x] = parent[parent[x]]
					x = parent[x]
				}
				return x
			}
			for _, sp := range m.splitPairs {
				a := internC(sp.large)
				b := internC(sp.small)
				ra, rb := findC(a), findC(b)
				if ra != rb {
					parent[rb] = ra
				}
			}
			compActive := make([]int, len(classes))
			for i, c := range classes {
				if hasActiveInClass(c) {
					r := findC(i)
					compActive[r]++
					if compActive[r] >= 2 {
						hasLiveSplit = true
						break
					}
				}
			}
			if !hasLiveSplit {
				// Any active small class means at least one ClassID rename occurred.
				for _, sp := range m.splitPairs {
					if hasActiveInClass(sp.small) {
						renamedClass = true
						break
					}
				}
			}
		}
	} else if m.touchSplit {
		hasLiveSplit = true
	}

	// Tier 2: Monotone Pure-Shrink Fast Path — only deactivations (and dead-peel splits
	// where at most one side retains active terms) touched fullReachable.
	if !m.touchActivate && !m.touchMerge && !hasLiveSplit && (m.touchDeactivate || m.touchSplit) {
		if renamedClass {
			m.csrValid = false
		}
		affectsSurviving := false
		for _, t := range m.dirtyDeactivated {
			if m.isSurvivingOrChild(t) {
				affectsSurviving = true
				break
			}
		}
		if !affectsSurviving {
			// Tier 2A: All deactivated terms inside fullReachable were already pruned
			// and are not direct children of any surviving term -> O(|D|) exact skip!
			m.stats.PureShrinkSyncs++
			m.stats.PrunedOnlyDeactSkips++
			m.epoch = e.epoch
			m.lastInputNodes = e.liveTermCount
			m.lastStats.InputNodes = e.liveTermCount
			m.clearDeltaBuffers()
			return nil
		}
		// Tier 2B: Run exact Eclear fixpoint strictly over `surviving \ D`.
		m.pureShrinkSurviving(curRoot)
		return nil
	}

	// Tier 3A: Self-Loop / Dead-Child Only Activate or Non-Reachable Self-Loop Merge Fast Path —
	// no deactivations, no splits, no reachable-into-reachable merges, and every newly activated
	// or merged-in term inside fullReachable is a live self-loop or dead-child term (and does
	// not revive any parent's previously inactive child inside fullReachable).
	if (m.touchActivate || (m.touchMerge && !m.mergeFullIntoFull)) && !m.touchDeactivate && !m.touchSplit && !m.mergeFullIntoFull {
		isIgnorableTerm := func(t RawID) bool {
			if !e.IsActiveTerm(t) {
				return true
			}
			if int(t) < len(e.buckets.parentHead) {
				for idx := e.buckets.parentHead[t]; idx != 0; idx = e.buckets.parentPool[idx].next {
					p := e.buckets.parentPool[idx].parent
					if e.IsActiveTerm(p) {
						if pc := e.forest.find(p); m.isClassFullReachable(pc) {
							return false
						}
					}
				}
			}
			head := e.forest.find(t)
			if !m.isClassFullReachable(head) {
				return true
			}
			tk := e.terms[t]
			if tk.Arity == 0 {
				return false
			}
			for i := uint8(0); i < tk.Arity; i++ {
				ch := tk.Children[i]
				if !e.IsActiveTerm(ch) {
					return true
				}
				dc := e.forest.find(ch)
				if dc == InvalidClass || dc == head {
					return true
				}
			}
			return false
		}
		allIgnorable := true
		for _, t := range m.dirtyActivated {
			if !isIgnorableTerm(t) {
				allIgnorable = false
				break
			}
		}
		if allIgnorable {
			for _, t := range m.mergeSmallMembers {
				if !isIgnorableTerm(t) {
					allIgnorable = false
					break
				}
			}
		}
		if allIgnorable {
			m.stats.RevivalConeSyncs++
			m.stats.SelfLoopActivateSkips++
			m.epoch = e.epoch
			m.lastInputNodes = e.liveTermCount
			m.lastStats.InputNodes = e.liveTermCount
			m.clearDeltaBuffers()
			return nil
		}
	}

	// Tier 3B: Revival Cone / Circuit-Breaker Reachable Eclear Sync.
	// Note: if touched dirty classes exceed CircuitBreakerFrac of fullReachable, record
	// a circuit-breaker full rebuild; both paths execute the exact reachable-BFS no-loop fixpoint.
	isCB := false
	if m.cfg.CircuitBreakerFrac > 0 && m.fullReachCount >= 64 {
		dirtyReach := 0
		for _, c := range m.dirtyClasses {
			if m.isClassFullReachable(c) {
				dirtyReach++
			}
		}
		if float64(dirtyReach) > float64(m.fullReachCount)*m.cfg.CircuitBreakerFrac {
			m.stats.CircuitBreakerRebuilds++
			isCB = true
		}
	}
	m.rebuildReachable(curRoot, isCB)
	return nil
}

// Rebuild wipes cached incremental state and recomputes exact reachable Eclear from scratch.
func (m *EclearMaintainer) Rebuild() error {
	if m.closed {
		return ErrEclearMaintainerClosed
	}
	m.needFullRebuild = true
	m.csrValid = false
	return m.Sync()
}

// Surviving syncs pending Engine mutations and returns a snapshot of the exact surviving
// Eclear pruned B-hypergraph (bit-identical SurvivingTerms & SurvivingByClass to Engine.EclearPrune).
func (m *EclearMaintainer) Surviving() (EclearPruneResult, error) {
	if err := m.Sync(); err != nil {
		return EclearPruneResult{}, err
	}
	return m.survivingSnapshot(), nil
}

func (m *EclearMaintainer) survivingSnapshot() EclearPruneResult {
	e := m.eng
	res := EclearPruneResult{
		Root:             m.rootClass,
		SurvivingTerms:   make([]RawID, len(m.surviving)),
		SurvivingByClass: make(map[ClassID][]RawID),
		Stats:            m.lastStats,
		Epoch:            m.epoch,
	}
	copy(res.SurvivingTerms, m.surviving)
	for _, tid := range m.surviving {
		cid := e.forest.find(tid)
		res.SurvivingByClass[cid] = append(res.SurvivingByClass[cid], tid)
	}
	return res
}

func (m *EclearMaintainer) ensureCSR() {
	e := m.eng
	numClasses := int(e.forest.nextClass)
	if m.csrValid && m.csrNumClass == numClasses {
		m.stats.CachedCSRExtracts++
		return
	}
	m.stats.RebuiltCSRExtracts++
	m.csrNumClass = numClasses
	if cap(m.csrOff) < numClasses+1 {
		m.csrOff = make([]int, numClasses+1)
	} else {
		m.csrOff = m.csrOff[:numClasses+1]
		clear(m.csrOff)
	}
	m.csrLeaves = m.csrLeaves[:0]
	for _, tid := range m.surviving {
		tk := e.terms[tid]
		if tk.Arity == 0 {
			m.csrLeaves = append(m.csrLeaves, tid)
			continue
		}
		for i := uint8(0); i < tk.Arity; i++ {
			dc := e.forest.find(tk.Children[i])
			dup := false
			for j := uint8(0); j < i; j++ {
				if e.forest.find(tk.Children[j]) == dc {
					dup = true
					break
				}
			}
			if !dup {
				m.csrOff[int(dc)+1]++
			}
		}
	}
	for c := 0; c < numClasses; c++ {
		m.csrOff[c+1] += m.csrOff[c]
	}
	totalAdj := m.csrOff[numClasses]
	if cap(m.csrAdj) < totalAdj {
		m.csrAdj = make([]RawID, totalAdj)
	} else {
		m.csrAdj = m.csrAdj[:totalAdj]
	}
	cursor := make([]int, numClasses)
	copy(cursor, m.csrOff[:numClasses])
	for _, tid := range m.surviving {
		tk := e.terms[tid]
		for i := uint8(0); i < tk.Arity; i++ {
			dc := e.forest.find(tk.Children[i])
			dup := false
			for j := uint8(0); j < i; j++ {
				if e.forest.find(tk.Children[j]) == dc {
					dup = true
					break
				}
			}
			if !dup {
				m.csrAdj[cursor[dc]] = tid
				cursor[dc]++
			}
		}
	}
	m.csrValid = true
}

// Extract syncs pending Engine mutations and executes monotone Knuth-Dijkstra extraction
// over the maintainer's persistent cached CSR reverse-adjacency for the live pruned core.
func (m *EclearMaintainer) Extract(costFn CostFunc) (*ExtractedDAG, EclearPruneResult, error) {
	if costFn == nil {
		costFn = AstSizeCost
	}
	if err := m.Sync(); err != nil {
		return nil, EclearPruneResult{}, err
	}
	e := m.eng
	if int(m.root) >= len(e.terms) || !e.IsActiveTerm(m.root) {
		return nil, EclearPruneResult{Epoch: e.epoch}, fmt.Errorf("%w: %d", ErrInactiveTerm, m.root)
	}
	pruned := m.survivingSnapshot()
	if len(m.surviving) == 0 {
		return nil, pruned, fmt.Errorf("%w: class %d", ErrUnextractable, m.rootClass)
	}

	m.ensureCSR()
	numClasses := m.csrNumClass
	if cap(m.extBestCost) < numClasses {
		m.extBestCost = make([]uint64, numClasses)
		m.extBestNode = make([]RawID, numClasses)
		m.extMemo = make([]int, numClasses)
		m.extVisiting = make([]bool, numClasses)
	} else {
		m.extBestCost = m.extBestCost[:numClasses]
		m.extBestNode = m.extBestNode[:numClasses]
		m.extMemo = m.extMemo[:numClasses]
		m.extVisiting = m.extVisiting[:numClasses]
	}
	for i := 0; i < numClasses; i++ {
		m.extBestCost[i] = InfCost
		m.extBestNode[i] = InvalidRaw
		m.extMemo[i] = -1
		m.extVisiting[i] = false
	}

	m.extHeap.reset()
	for _, tid := range m.csrLeaves {
		tk := e.terms[tid]
		c := costFn(tk, nil)
		if c != InfCost {
			cid := e.forest.find(tid)
			m.extHeap.push(costHeapEntry{cost: c, node: tid, class: cid})
		}
	}

	bestCost := m.extBestCost
	bestNode := m.extBestNode
	pOff := m.csrOff
	pAdj := m.csrAdj

	evalNode := func(tid RawID) (uint64, bool, error) {
		tk := e.terms[tid]
		if tk.Arity == 0 {
			c := costFn(tk, nil)
			return c, c != InfCost, nil
		}
		var chBuf [MaxTermArity]uint64
		var maxC uint64
		for i := uint8(0); i < tk.Arity; i++ {
			dc := e.forest.find(tk.Children[i])
			cc := bestCost[dc]
			if cc == InfCost {
				return InfCost, false, nil
			}
			chBuf[i] = cc
			if cc > maxC {
				maxC = cc
			}
		}
		c := costFn(tk, chBuf[:tk.Arity])
		if c == InfCost {
			return InfCost, false, nil
		}
		if c <= maxC {
			return InfCost, false, fmt.Errorf("%w: term %d (op=%d arity=%d) produced cost %d <= max child cost %d",
				ErrNonSuperiorCost, tid, tk.Op, tk.Arity, c, maxC)
		}
		return c, true, nil
	}

	for len(m.extHeap.items) > 0 {
		top := m.extHeap.pop()
		curC := bestCost[top.class]
		curN := bestNode[top.class]
		if !betterCandidate(top.cost, top.node, curC, curN) {
			continue
		}
		bestCost[top.class] = top.cost
		bestNode[top.class] = top.node
		if top.cost < curC {
			start, end := pOff[top.class], pOff[top.class+1]
			for idx := start; idx < end; idx++ {
				p := pAdj[idx]
				pc := e.forest.find(p)
				if bestCost[pc] <= top.cost {
					continue
				}
				cost, ok, err := evalNode(p)
				if err != nil {
					return nil, pruned, err
				}
				if !ok {
					continue
				}
				if betterCandidate(cost, p, bestCost[pc], bestNode[pc]) {
					m.extHeap.push(costHeapEntry{cost: cost, node: p, class: pc})
				}
			}
		}
	}

	if bestCost[m.rootClass] == InfCost {
		return nil, pruned, fmt.Errorf("%w: class %d", ErrUnextractable, m.rootClass)
	}

	nodes := make([]ExtractedNode, 0, len(pruned.SurvivingByClass))
	memo := m.extMemo
	visiting := m.extVisiting
	var nextSynth uint32

	var build func(c ClassID) (int, error)
	build = func(c ClassID) (int, error) {
		if idx := memo[c]; idx >= 0 {
			return idx, nil
		}
		if visiting[c] {
			return -1, fmt.Errorf("%w: cycle in incremental Eclear bestNode graph at class %d", ErrInvalidProof, c)
		}
		visiting[c] = true
		defer func() { visiting[c] = false }()

		src := bestNode[c]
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
			Cost:        bestCost[c],
			SourceRawID: src,
			SourceClass: c,
			TermID:      termID,
		})
		memo[c] = idx
		return idx, nil
	}

	rootID, err := build(m.rootClass)
	if err != nil {
		return nil, pruned, err
	}
	return &ExtractedDAG{
		RootID:    rootID,
		TotalCost: bestCost[m.rootClass],
		Epoch:     e.epoch,
		Nodes:     nodes,
	}, pruned, nil
}

// CheckInvariants audits the EclearMaintainer's incremental state against a clean batch
// Engine.EclearPrune call, verifying bit-exact SurvivingTerms parity and internal index integrity.
func (m *EclearMaintainer) CheckInvariants() error {
	if err := m.Sync(); err != nil {
		return err
	}
	e := m.eng
	if int(m.root) >= len(e.terms) || !e.IsActiveTerm(m.root) {
		if len(m.surviving) != 0 {
			return fmt.Errorf("eclear invariant: inactive root %d retains %d surviving terms", m.root, len(m.surviving))
		}
		return nil
	}
	rootClass := e.forest.find(m.root)
	if m.rootClass != rootClass {
		return fmt.Errorf("eclear invariant: rootClass=%d != live find(root)=%d", m.rootClass, rootClass)
	}
	batch := e.EclearPrune(rootClass)
	if !slices.Equal(m.surviving, batch.SurvivingTerms) {
		return fmt.Errorf("eclear invariant: surviving mismatch inc=%v batch=%v", m.surviving, batch.SurvivingTerms)
	}

	// Verify survivingMark and survivingChildRef bijections.
	expectedChildRef := make([]uint32, len(e.terms))
	inSurv := make([]bool, len(e.terms))
	for _, tid := range m.surviving {
		if int(tid) >= len(m.survivingMark) || m.survivingMark[tid] != 1 {
			return fmt.Errorf("eclear invariant: surviving term %d missing survivingMark", tid)
		}
		inSurv[tid] = true
		tk := e.terms[tid]
		for i := uint8(0); i < tk.Arity; i++ {
			expectedChildRef[tk.Children[i]]++
		}
	}
	for tid := RawID(0); int(tid) < len(e.terms); tid++ {
		if int(tid) < len(m.survivingMark) && (m.survivingMark[tid] != 0) != inSurv[tid] {
			return fmt.Errorf("eclear invariant: stale survivingMark[%d]=%d", tid, m.survivingMark[tid])
		}
		if int(tid) < len(m.survivingChildRef) && m.survivingChildRef[tid] != expectedChildRef[tid] {
			return fmt.Errorf("eclear invariant: survivingChildRef[%d]=%d want %d",
				tid, m.survivingChildRef[tid], expectedChildRef[tid])
		}
	}
	return nil
}
