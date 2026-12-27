package egglog

import "fmt"

// EclearEdge represents a directed B-hyperedge (e-node) in an e-graph hypergraph
// modeled after Sun, Ye & Li (arXiv:2612.04180): Head is the owning canonical e-class,
// Children are its operand e-classes (empty for arity-0 leaves), and Weight is its local cost.
type EclearEdge struct {
	ID       int
	Head     int
	Children []int
	Weight   uint64
}

// EclearPruneStats reports deterministic per-category pruning telemetry from Eclear.
type EclearPruneStats struct {
	InputNodes              int
	SurvivingNodes          int
	PrunedSelfLoops         int
	PrunedNonProductive     int
	PrunedUnreachable       int
	PrunedRootContextCycles int
}

// EclearPruneGraphResult holds the pruned B-hypergraph and deterministic statistics
// returned by EclearPruneGraph.
type EclearPruneGraphResult struct {
	Root         int
	Surviving    []EclearEdge
	SurvivingIDs []int
	Stats        EclearPruneStats
}

// EclearPruneResult holds the surviving active e-nodes of an Engine after lossless
// Eclear removable-cycle pruning relative to canonical root e-class Root.
type EclearPruneResult struct {
	Root             ClassID
	SurvivingTerms   []RawID
	SurvivingByClass map[ClassID][]RawID
	Stats            EclearPruneStats
	Epoch            uint64
}

type eclearCompactEdge struct {
	orig     EclearEdge
	head     int
	children []int
}

// eclearHasSelfLoop reports whether head appears among children (Phase 1a self-loop check).
func eclearHasSelfLoop(head int, children []int) bool {
	for _, c := range children {
		if c == head {
			return true
		}
	}
	return false
}

// eclearComputeProductive runs an O(|V|+|E|) queue-based bottom-up productive fixed-point
// pass over cur.
func eclearComputeProductive(numVerts int, cur []eclearCompactEdge) []bool {
	prod := make([]bool, numVerts)
	if len(cur) == 0 {
		return prod
	}

	rem := make([]int, len(cur))
	deg := make([]int, numVerts)
	for i := range cur {
		chs := cur[i].children
		if len(chs) == 0 {
			continue
		}
		u := 0
		for j, c := range chs {
			dup := false
			for k := 0; k < j; k++ {
				if chs[k] == c {
					dup = true
					break
				}
			}
			if !dup {
				u++
				deg[c]++
			}
		}
		rem[i] = u
	}

	offsets := make([]int, numVerts+1)
	for v := 0; v < numVerts; v++ {
		offsets[v+1] = offsets[v] + deg[v]
	}
	adj := make([]int, offsets[numVerts])
	cursor := make([]int, numVerts)
	copy(cursor, offsets[:numVerts])

	queue := make([]int, 0, numVerts)
	for i := range cur {
		chs := cur[i].children
		if len(chs) == 0 {
			h := cur[i].head
			if !prod[h] {
				prod[h] = true
				queue = append(queue, h)
			}
			continue
		}
		for j, c := range chs {
			dup := false
			for k := 0; k < j; k++ {
				if chs[k] == c {
					dup = true
					break
				}
			}
			if !dup {
				adj[cursor[c]] = i
				cursor[c]++
			}
		}
	}

	for head := 0; head < len(queue); head++ {
		c := queue[head]
		start, end := offsets[c], offsets[c+1]
		for p := start; p < end; p++ {
			ei := adj[p]
			rem[ei]--
			if rem[ei] == 0 {
				h := cur[ei].head
				if !prod[h] {
					prod[h] = true
					queue = append(queue, h)
				}
			}
		}
	}
	return prod
}

// eclearBuildHeadCSR builds a compact CSR adjacency list mapping each vertex h
// to the slice of edge indices in cur with head == h.
func eclearBuildHeadCSR(numVerts int, cur []eclearCompactEdge) (offsets []int, edges []int) {
	deg := make([]int, numVerts)
	for i := range cur {
		deg[cur[i].head]++
	}
	offsets = make([]int, numVerts+1)
	for v := 0; v < numVerts; v++ {
		offsets[v+1] = offsets[v] + deg[v]
	}
	edges = make([]int, offsets[numVerts])
	cursor := make([]int, numVerts)
	copy(cursor, offsets[:numVerts])
	for i := range cur {
		h := cur[i].head
		edges[cursor[h]] = i
		cursor[h]++
	}
	return offsets, edges
}

// eclearComputeReachable runs an O(|V|+|E|) top-down BFS from rootIdx.
func eclearComputeReachable(numVerts int, rootIdx int, cur []eclearCompactEdge, headOff, headEdges []int) []bool {
	reach := make([]bool, numVerts)
	if rootIdx < 0 || rootIdx >= numVerts {
		return reach
	}
	reach[rootIdx] = true
	queue := make([]int, 1, 16)
	queue[0] = rootIdx
	for qh := 0; qh < len(queue); qh++ {
		u := queue[qh]
		start, end := headOff[u], headOff[u+1]
		for p := start; p < end; p++ {
			ei := headEdges[p]
			for _, c := range cur[ei].children {
				if !reach[c] {
					reach[c] = true
					queue = append(queue, c)
				}
			}
		}
	}
	return reach
}

// eclearComputeSCCs computes Tarjan strongly connected component IDs for the downward
// head -> child dependency graph in O(|V|+|E|) iterative time (zero stack overflow risk),
// returning sccID per vertex and the total SCC count.
func eclearComputeSCCs(numVerts int, cur []eclearCompactEdge, headOff, headEdges []int) ([]int, int) {
	index := make([]int, numVerts)
	lowlink := make([]int, numVerts)
	onStack := make([]bool, numVerts)
	sccID := make([]int, numVerts)
	for i := 0; i < numVerts; i++ {
		index[i] = -1
		sccID[i] = -1
	}

	var tarjanStack []int
	nextIdx := 0
	nextSCC := 0

	type frame struct {
		v      int
		edgeP  int
		childI int
	}
	var callStack []frame

	for startV := 0; startV < numVerts; startV++ {
		if index[startV] != -1 {
			continue
		}
		index[startV] = nextIdx
		lowlink[startV] = nextIdx
		nextIdx++
		tarjanStack = append(tarjanStack, startV)
		onStack[startV] = true
		callStack = append(callStack, frame{v: startV, edgeP: headOff[startV], childI: 0})

		for len(callStack) > 0 {
			top := &callStack[len(callStack)-1]
			v := top.v
			endP := headOff[v+1]
			advanced := false

			for top.edgeP < endP {
				ei := headEdges[top.edgeP]
				chs := cur[ei].children
				if top.childI < len(chs) {
					w := chs[top.childI]
					top.childI++
					if index[w] == -1 {
						index[w] = nextIdx
						lowlink[w] = nextIdx
						nextIdx++
						tarjanStack = append(tarjanStack, w)
						onStack[w] = true
						callStack = append(callStack, frame{v: w, edgeP: headOff[w], childI: 0})
						advanced = true
						break
					} else if onStack[w] {
						if index[w] < lowlink[v] {
							lowlink[v] = index[w]
						}
					}
				} else {
					top.edgeP++
					top.childI = 0
				}
			}

			if advanced {
				continue
			}

			if lowlink[v] == index[v] {
				for {
					w := tarjanStack[len(tarjanStack)-1]
					tarjanStack = tarjanStack[:len(tarjanStack)-1]
					onStack[w] = false
					sccID[w] = nextSCC
					if w == v {
						break
					}
				}
				nextSCC++
			}

			callStack = callStack[:len(callStack)-1]
			if len(callStack) > 0 {
				parent := callStack[len(callStack)-1].v
				if lowlink[v] < lowlink[parent] {
					lowlink[parent] = lowlink[v]
				}
			}
		}
	}
	return sccID, nextSCC
}

// eclearSCCContext precomputes O(|V|+|E|) per-SCC member lists, local vertex indices,
// and external root-reachable SCC entry sets so both local-dead productivity and
// root-context reachability run strictly inside each non-trivial SCC S (O(|S|+|E_S|))
// with exact mathematical equivalence to global removeHead/removeHeads.
type eclearSCCContext struct {
	scc        []int
	sccMembers [][]int // vertices belonging to SCC s (only populated for |S| > 1)
	sccEntries [][]int // external root-reachable entries into SCC s
	localIdx   []int   // global vertex v -> 0..|S|-1 within scc[v]
	prodCache  map[int][]bool
	reachCache map[int][]bool
}

func buildEclearSCCContext(
	numVerts, rootIdx int,
	cur []eclearCompactEdge,
	reachGlobal []bool,
	scc []int,
	numSCC int,
) *eclearSCCContext {
	sizes := make([]int, numSCC)
	for v := 0; v < numVerts; v++ {
		sizes[scc[v]]++
	}
	members := make([][]int, numSCC)
	localIdx := make([]int, numVerts)
	for v := 0; v < numVerts; v++ {
		s := scc[v]
		if sizes[s] > 1 {
			localIdx[v] = len(members[s])
			members[s] = append(members[s], v)
		}
	}

	entries := make([][]int, numSCC)
	entrySeen := make([]bool, numVerts)
	if rootIdx >= 0 && rootIdx < numVerts && sizes[scc[rootIdx]] > 1 {
		entries[scc[rootIdx]] = append(entries[scc[rootIdx]], rootIdx)
		entrySeen[rootIdx] = true
	}
	for i := range cur {
		u := cur[i].head
		if !reachGlobal[u] {
			continue
		}
		su := scc[u]
		for _, c := range cur[i].children {
			sc := scc[c]
			if sc != su && sizes[sc] > 1 && !entrySeen[c] {
				entrySeen[c] = true
				entries[sc] = append(entries[sc], c)
			}
		}
	}

	return &eclearSCCContext{
		scc:        scc,
		sccMembers: members,
		sccEntries: entries,
		localIdx:   localIdx,
		prodCache:  make(map[int][]bool),
		reachCache: make(map[int][]bool),
	}
}

// computeSCCProdWithout computes exact productivity inside SCC S = scc[forbidHead]
// with all edges of head forbidHead removed. Every child outside S retains prodGlobal[c].
func (ctx *eclearSCCContext) computeSCCProdWithout(
	forbidHead int,
	cur []eclearCompactEdge,
	headOff, headEdges []int,
	prodGlobal []bool,
) []bool {
	if cached, ok := ctx.prodCache[forbidHead]; ok {
		return cached
	}
	s := ctx.scc[forbidHead]
	verts := ctx.sccMembers[s]
	k := len(verts)
	localProd := make([]bool, k)

	// Iterative monotone fixed-point strictly over the k vertices of SCC S.
	changed := true
	for changed {
		changed = false
		for li, v := range verts {
			if v == forbidHead || localProd[li] {
				continue
			}
			start, end := headOff[v], headOff[v+1]
			for p := start; p < end; p++ {
				ei := headEdges[p]
				allOK := true
				for _, c := range cur[ei].children {
					if ctx.scc[c] == s {
						if !localProd[ctx.localIdx[c]] {
							allOK = false
							break
						}
					} else if !prodGlobal[c] {
						allOK = false
						break
					}
				}
				if allOK {
					localProd[li] = true
					changed = true
					break
				}
			}
		}
	}
	ctx.prodCache[forbidHead] = localProd
	return localProd
}

// computeSCCReachWithout runs BFS strictly inside SCC S from ctx.sccEntries[S]
// while skipping outgoing edges from vertices marked forbidden in localForbid.
func (ctx *eclearSCCContext) computeSCCReachWithout(
	s int,
	cur []eclearCompactEdge,
	headOff, headEdges []int,
	localForbid []bool,
) []bool {
	verts := ctx.sccMembers[s]
	k := len(verts)
	reach := make([]bool, k)
	entries := ctx.sccEntries[s]
	if len(entries) == 0 {
		return reach
	}
	queue := make([]int, 0, k)
	for _, ev := range entries {
		li := ctx.localIdx[ev]
		if !reach[li] {
			reach[li] = true
			queue = append(queue, ev)
		}
	}
	for qh := 0; qh < len(queue); qh++ {
		u := queue[qh]
		if localForbid[ctx.localIdx[u]] {
			continue
		}
		start, end := headOff[u], headOff[u+1]
		for p := start; p < end; p++ {
			ei := headEdges[p]
			for _, c := range cur[ei].children {
				if ctx.scc[c] == s {
					lc := ctx.localIdx[c]
					if !reach[lc] {
						reach[lc] = true
						queue = append(queue, c)
					}
				}
			}
		}
	}
	return reach
}

// eclearProductiveCheck implements Phase 1b (global + SCC-localized local-dead productive guard).
func eclearProductiveCheck(
	cur []eclearCompactEdge,
	e eclearCompactEdge,
	headOff, headEdges []int,
	prodGlobal []bool,
	ctx *eclearSCCContext,
) bool {
	if len(e.children) == 0 {
		return true
	}
	for _, c := range e.children {
		if !prodGlobal[c] {
			return false
		}
	}
	h := e.head
	hSCC := ctx.scc[h]
	if len(ctx.sccMembers[hSCC]) <= 1 {
		return true
	}
	needLocalCheck := false
	for _, c := range e.children {
		if c != h && ctx.scc[c] == hSCC {
			needLocalCheck = true
			break
		}
	}
	if !needLocalCheck {
		return true
	}
	localProd := ctx.computeSCCProdWithout(h, cur, headOff, headEdges, prodGlobal)
	for _, c := range e.children {
		if c != h && ctx.scc[c] == hSCC && !localProd[ctx.localIdx[c]] {
			return false
		}
	}
	return true
}

// eclearRootContextCheck implements Phase 2b (arXiv:2612.04180 root-context removable-cycle filter):
// verifies that e.head remains downward-reachable from rootIdx when all e.children are forbidden.
func eclearRootContextCheck(
	rootIdx int,
	cur []eclearCompactEdge,
	e eclearCompactEdge,
	headOff, headEdges []int,
	ctx *eclearSCCContext,
) bool {
	if e.head == rootIdx || len(e.children) == 0 {
		return true
	}
	hSCC := ctx.scc[e.head]
	verts := ctx.sccMembers[hSCC]
	if len(verts) <= 1 {
		return true
	}
	var sccChildren [8]int
	sccCount := 0
	var sccOverflow []int
	for _, c := range e.children {
		if c == rootIdx {
			return false
		}
		if ctx.scc[c] != hSCC {
			continue
		}
		dup := false
		for i := 0; i < sccCount; i++ {
			if sccChildren[i] == c {
				dup = true
				break
			}
		}
		if !dup && len(sccOverflow) > 0 {
			for _, x := range sccOverflow {
				if x == c {
					dup = true
					break
				}
			}
		}
		if dup {
			continue
		}
		if sccCount < len(sccChildren) {
			sccChildren[sccCount] = c
			sccCount++
		} else {
			sccOverflow = append(sccOverflow, c)
		}
	}
	if sccCount == 0 {
		return true
	}
	if sccCount == 1 && len(sccOverflow) == 0 {
		c := sccChildren[0]
		reachW, ok := ctx.reachCache[c]
		if !ok {
			localForbid := make([]bool, len(verts))
			localForbid[ctx.localIdx[c]] = true
			reachW = ctx.computeSCCReachWithout(hSCC, cur, headOff, headEdges, localForbid)
			ctx.reachCache[c] = reachW
		}
		return reachW[ctx.localIdx[e.head]]
	}

	localForbid := make([]bool, len(verts))
	for i := 0; i < sccCount; i++ {
		localForbid[ctx.localIdx[sccChildren[i]]] = true
	}
	for _, c := range sccOverflow {
		localForbid[ctx.localIdx[c]] = true
	}
	reachW := ctx.computeSCCReachWithout(hSCC, cur, headOff, headEdges, localForbid)
	return reachW[ctx.localIdx[e.head]]
}

// EclearPruneGraph executes lossless polynomial B-hypergraph removable-cycle pruning
// (Sun, Ye & Li, arXiv:2612.04180) on a standalone B-hypergraph relative to designated root.
// It achieves bit-exact parity with the Pure-Init Lean 4.37.0 specification `eclearPruneWithStats`.
func EclearPruneGraph(root int, edges []EclearEdge) EclearPruneGraphResult {
	res := EclearPruneGraphResult{
		Root: root,
		Stats: EclearPruneStats{
			InputNodes: len(edges),
		},
	}
	if len(edges) == 0 {
		return res
	}

	// Compact vertex IDs into dense 0..numVerts-1 indices.
	idToDense := make(map[int]int, len(edges)+1)
	intern := func(v int) int {
		if idx, ok := idToDense[v]; ok {
			return idx
		}
		idx := len(idToDense)
		idToDense[v] = idx
		return idx
	}
	rootIdx := intern(root)
	cur := make([]eclearCompactEdge, len(edges))
	for i, e := range edges {
		h := intern(e.Head)
		var chs []int
		if len(e.Children) > 0 {
			chs = make([]int, len(e.Children))
			for j, c := range e.Children {
				chs[j] = intern(c)
			}
		}
		cur[i] = eclearCompactEdge{
			orig:     e,
			head:     h,
			children: chs,
		}
	}
	numVerts := len(idToDense)

	next := make([]eclearCompactEdge, 0, len(cur))
	for len(cur) > 0 {
		headOff, headEdges := eclearBuildHeadCSR(numVerts, cur)
		prodGlobal := eclearComputeProductive(numVerts, cur)
		reachGlobal := eclearComputeReachable(numVerts, rootIdx, cur, headOff, headEdges)
		scc, numSCC := eclearComputeSCCs(numVerts, cur, headOff, headEdges)
		ctx := buildEclearSCCContext(numVerts, rootIdx, cur, reachGlobal, scc, numSCC)

		next = next[:0]
		for _, e := range cur {
			if eclearHasSelfLoop(e.head, e.children) {
				res.Stats.PrunedSelfLoops++
				continue
			}
			if !eclearProductiveCheck(cur, e, headOff, headEdges, prodGlobal, ctx) {
				res.Stats.PrunedNonProductive++
				continue
			}
			if !reachGlobal[e.head] {
				res.Stats.PrunedUnreachable++
				continue
			}
			if !eclearRootContextCheck(rootIdx, cur, e, headOff, headEdges, ctx) {
				res.Stats.PrunedRootContextCycles++
				continue
			}
			next = append(next, e)
		}
		if len(next) == len(cur) {
			break
		}
		cur, next = next, cur
	}

	res.Stats.SurvivingNodes = len(cur)
	res.Surviving = make([]EclearEdge, len(cur))
	res.SurvivingIDs = make([]int, len(cur))
	for i, ce := range cur {
		res.Surviving[i] = ce.orig
		res.SurvivingIDs[i] = ce.orig.ID
	}
	return res
}

// EclearPrune runs lossless polynomial B-hypergraph removable-cycle pruning directly over
// the Engine's canonical e-classes and active e-nodes rooted at canonical class `root`.
// Strictly read-only (never mutates Engine state).
func (e *Engine) EclearPrune(root ClassID) EclearPruneResult {
	res := EclearPruneResult{
		Root:             root,
		SurvivingByClass: make(map[ClassID][]RawID),
		Epoch:            e.epoch,
	}
	if root == InvalidClass || e.forest.classSize(root) == 0 {
		return res
	}

	edges := make([]EclearEdge, 0, e.liveTermCount)
	deadSentinel := -1
	for id := RawID(0); int(id) < len(e.terms); id++ {
		if !e.IsActiveTerm(id) {
			continue
		}
		head := e.forest.find(id)
		if head == InvalidClass {
			continue
		}
		tk := e.terms[id]
		var chs []int
		if tk.Arity > 0 {
			chs = make([]int, tk.Arity)
			for i := uint8(0); i < tk.Arity; i++ {
				ch := tk.Children[i]
				if !e.IsActiveTerm(ch) {
					chs[i] = deadSentinel
					deadSentinel--
				} else {
					dc := e.forest.find(ch)
					if dc == InvalidClass {
						chs[i] = deadSentinel
						deadSentinel--
					} else {
						chs[i] = int(dc)
					}
				}
			}
		}
		edges = append(edges, EclearEdge{
			ID:       int(id),
			Head:     int(head),
			Children: chs,
			Weight:   1,
		})
	}

	gRes := EclearPruneGraph(int(root), edges)
	res.Stats = gRes.Stats
	res.SurvivingTerms = make([]RawID, len(gRes.Surviving))
	for i, se := range gRes.Surviving {
		tid := RawID(se.ID)
		cid := ClassID(se.Head)
		res.SurvivingTerms[i] = tid
		res.SurvivingByClass[cid] = append(res.SurvivingByClass[cid], tid)
	}
	return res
}

// EclearExtract performs lossless Eclear removable-cycle pruning relative to root's
// canonical e-class, followed by monotone Knuth-Dijkstra extraction strictly over
// the surviving pruned B-hypergraph. Preserves exact optimal extraction cost while
// skipping all self-loops, non-productive cycles, unreachable islands, and
// root-context-dead cycles.
func (e *Engine) EclearExtract(root RawID, costFn CostFunc) (*ExtractedDAG, EclearPruneResult, error) {
	if costFn == nil {
		costFn = AstSizeCost
	}
	if !e.IsActiveTerm(root) {
		return nil, EclearPruneResult{Epoch: e.epoch}, fmt.Errorf("%w: %d", ErrInactiveTerm, root)
	}
	rootClass := e.forest.find(root)
	pruned := e.EclearPrune(rootClass)
	if len(pruned.SurvivingTerms) == 0 {
		return nil, pruned, fmt.Errorf("%w: class %d", ErrUnextractable, rootClass)
	}

	// Flat noscan tables indexed by ClassID for fast cache-friendly Knuth-Dijkstra.
	numClasses := int(e.forest.nextClass)
	bestCost := make([]uint64, numClasses)
	bestNode := make([]RawID, numClasses)
	for i := 0; i < numClasses; i++ {
		bestCost[i] = InfCost
		bestNode[i] = InvalidRaw
	}

	// Build CSR reverse child -> surviving parent adjacency strictly over surviving e-nodes.
	deg := make([]int, numClasses)
	var heap costMinHeap
	heap.items = make([]costHeapEntry, 0, len(pruned.SurvivingTerms))
	for _, tid := range pruned.SurvivingTerms {
		tk := e.terms[tid]
		cid := e.forest.find(tid)
		if tk.Arity == 0 {
			c := costFn(tk, nil)
			if c != InfCost {
				heap.push(costHeapEntry{cost: c, node: tid, class: cid})
			}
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
				deg[dc]++
			}
		}
	}
	pOff := make([]int, numClasses+1)
	for c := 0; c < numClasses; c++ {
		pOff[c+1] = pOff[c] + deg[c]
	}
	pAdj := make([]RawID, pOff[numClasses])
	pCur := make([]int, numClasses)
	copy(pCur, pOff[:numClasses])
	for _, tid := range pruned.SurvivingTerms {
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
				pAdj[pCur[dc]] = tid
				pCur[dc]++
			}
		}
	}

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

	for len(heap.items) > 0 {
		top := heap.pop()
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
				cost, ok, err := evalNode(p)
				if err != nil {
					return nil, pruned, err
				}
				if !ok {
					continue
				}
				pc := e.forest.find(p)
				if betterCandidate(cost, p, bestCost[pc], bestNode[pc]) {
					heap.push(costHeapEntry{cost: cost, node: p, class: pc})
				}
			}
		}
	}

	if bestCost[rootClass] == InfCost {
		return nil, pruned, fmt.Errorf("%w: class %d", ErrUnextractable, rootClass)
	}

	nodes := make([]ExtractedNode, 0, len(pruned.SurvivingByClass))
	memo := make([]int, numClasses)
	for i := range memo {
		memo[i] = -1
	}
	visiting := make([]bool, numClasses)
	var nextSynth uint32

	var build func(c ClassID) (int, error)
	build = func(c ClassID) (int, error) {
		if idx := memo[c]; idx >= 0 {
			return idx, nil
		}
		if visiting[c] {
			return -1, fmt.Errorf("%w: cycle in Eclear bestNode graph at class %d", ErrInvalidProof, c)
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

	rootID, err := build(rootClass)
	if err != nil {
		return nil, pruned, err
	}
	return &ExtractedDAG{
		RootID:    rootID,
		TotalCost: bestCost[rootClass],
		Epoch:     e.epoch,
		Nodes:     nodes,
	}, pruned, nil
}
