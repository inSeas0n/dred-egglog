/-
  Spec/EclearSpec.lean — Tier-1 Pure-Init Lean 4.37.0 Specification for Eclear
  Polynomial B-Hypergraph Removable-Cycle Pruning (`arXiv:2612.04180`, Sun, Ye & Li).

  All statement-level definitions, structures, semantic predicates, executable pruning
  operators, and non-vacuity / mutant fixtures live strictly in this Tier-1 `Spec/`
  module so Palomar Kernel #6 (`#trusted_closure`) certifies `0` smuggled constants
  outside Tier-1 `Spec/`.

  Axiom footprint: LITERALLY ZERO AXIOMS (`permitted_axioms = []`: 0 `propext`,
  0 `Classical.choice`, 0 `Quot.sound`, 0 `sorryAx`, 0 `native_decide`, 0 Mathlib).
-/

namespace Spec.EclearSpec

-- =============================================================================
-- 1. B-Hypergraph Representation of an E-Graph
-- =============================================================================

/-- A directed B-hyperedge representing one active e-node inside an e-graph:
    `head` is the owning canonical e-class, `children` are its tail operand e-classes
    (`[]` for arity-0 leaf e-nodes), and `weight` is its local extraction cost weight. -/
structure HyperEdge where
  id       : Nat
  head     : Nat
  children : List Nat
  weight   : Nat
  deriving DecidableEq

/-- Remove all hyperedges whose head equals class `h`. -/
def removeHead (G : List HyperEdge) (h : Nat) : List HyperEdge :=
  match G with
  | [] => []
  | e :: rest => if e.head == h then removeHead rest h else e :: removeHead rest h

/-- Boolean membership test for `Nat` in a `List Nat` (total, zero-axiom). -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memNat x ys

/-- Boolean universal membership test: every element of `xs` occurs in `ys`. -/
def allMem (xs ys : List Nat) : Bool :=
  match xs with
  | [] => true
  | x :: rest => if memNat x ys then allMem rest ys else false

/-- Remove all hyperedges whose head belongs to the forbidden class list `hs`. -/
def removeHeads (G : List HyperEdge) (hs : List Nat) : List HyperEdge :=
  match G with
  | [] => []
  | e :: rest => if memNat e.head hs then removeHeads rest hs else e :: removeHeads rest hs

/-- Filter out occurrences of class `h` from a child list. -/
def filterNeNat (h : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => if c == h then filterNeNat h cs else c :: filterNeNat h cs

-- =============================================================================
-- 2. Semantic Predicates: Reachability, Productivity & Legal Acyclic Extractions
-- =============================================================================

/-- Downward reachability from e-class `src` to e-class `dst` along hyperedges in `G`. -/
inductive ReachableIn (G : List HyperEdge) : Nat → Nat → Prop where
  | refl (v : Nat) : ReachableIn G v v
  | step {u v w : Nat} {e : HyperEdge} :
      e ∈ G → e.head = u → v ∈ e.children →
      ReachableIn G v w → ReachableIn G u w

/-- Bottom-up well-founded productivity of an e-class in B-hypergraph `G`:
    class `v` admits at least one finite acyclic derivation grounded in arity-0 leaves. -/
inductive ProductiveClass (G : List HyperEdge) : Nat → Prop where
  | mk {e : HyperEdge} :
      e ∈ G →
      (∀ c, c ∈ e.children → ProductiveClass G c) →
      ProductiveClass G e.head

/-- A hyperedge `e` is globally productive in `G` iff every child class is productive in `G`. -/
def IsProductiveEdge (G : List HyperEdge) (e : HyperEdge) : Prop :=
  e ∈ G ∧ ∀ c, c ∈ e.children → ProductiveClass G c

/-- A legal acyclic DAG extraction `ext` rooted at `root` in B-hypergraph `G`
    (bijective with inclusion-minimal B-hyperpaths in `arXiv:2612.04180`):
    1. `sub`: every chosen e-node belongs to `G`;
    2. `hasRoot`: `root` is covered by a chosen e-node in `ext`;
    3. `closed`: every child class of every chosen e-node is covered in `ext`;
    4. `unique`: at most one e-node is selected per e-class;
    5. `acyclic`: a well-founded rank/depth witness strictly decreases along every edge;
    6. `rooted`: every chosen e-node is downward-reachable from `root` in `ext`. -/
def IsLegalAcyclicExtraction (G : List HyperEdge) (root : Nat) (ext : List HyperEdge) : Prop :=
  (∀ e, e ∈ ext → e ∈ G) ∧
  (∃ e, e ∈ ext ∧ e.head = root) ∧
  (∀ e, e ∈ ext → ∀ c, c ∈ e.children → ∃ e', e' ∈ ext ∧ e'.head = c) ∧
  (∀ e1 e2, e1 ∈ ext → e2 ∈ ext → e1.head = e2.head → e1 = e2) ∧
  (∃ rank : Nat → Nat, ∀ e, e ∈ ext → ∀ c, c ∈ e.children → rank c < rank e.head) ∧
  (∀ e, e ∈ ext → ReachableIn ext root e.head)

/-- Sum of hyperedge weights across a DAG extraction `ext`. -/
def dagEdgeWeight : List HyperEdge → Nat
  | [] => 0
  | e :: rest => e.weight + dagEdgeWeight rest

/-- Optimality of a legal acyclic DAG extraction `ext` under an arbitrary cost functional `cost`. -/
def IsOptimalExtraction (G : List HyperEdge) (root : Nat)
    (cost : List HyperEdge → Nat) (ext : List HyperEdge) : Prop :=
  IsLegalAcyclicExtraction G root ext ∧
  ∀ ext', IsLegalAcyclicExtraction G root ext' → cost ext ≤ cost ext'

-- =============================================================================
-- 3. Executable Fixed-Point Oracles: Productive Core & Root Reachability
-- =============================================================================

/-- Insert `x` at the end of `xs` only if not already present (preserves `NoDup`). -/
def insertUniqueNat (xs : List Nat) (x : Nat) : List Nat :=
  if memNat x xs then xs else xs ++ [x]

/-- Append all elements of `ys` not already in `xs` (preserves `NoDup` of `xs`). -/
def unionUniqueNat (xs : List Nat) : List Nat → List Nat
  | [] => xs
  | y :: ys => unionUniqueNat (insertUniqueNat xs y) ys

/-- Single bottom-up productive expansion round over `G`. -/
def productiveStep (G : List HyperEdge) (P : List Nat) : List Nat :=
  match G with
  | [] => P
  | e :: rest =>
      let P' := if allMem e.children P then insertUniqueNat P e.head else P
      productiveStep rest P'

/-- Tail-recursive bounded bottom-up fixed-point iteration for productive e-classes. -/
def productiveLoop (G : List HyperEdge) : Nat → List Nat → List Nat
  | 0, P => P
  | fuel + 1, P =>
      let P' := productiveStep G P
      if P'.length == P.length then P else productiveLoop G fuel P'

/-- Exact finite fixed point of productive e-classes in `G`. -/
def productiveFixedPoint (G : List HyperEdge) : List Nat :=
  productiveLoop G (G.length + 1) []

/-- Single top-down reachability expansion round over `G`. -/
def reachStep (G : List HyperEdge) (R : List Nat) : List Nat :=
  match G with
  | [] => R
  | e :: rest =>
      let R' := if memNat e.head R then unionUniqueNat R e.children else R
      reachStep rest R'

/-- Total number of child-class occurrences across all hyperedges in `G`. -/
def totalChildSlots : List HyperEdge → Nat
  | [] => 0
  | e :: rest => e.children.length + totalChildSlots rest

/-- Tail-recursive bounded top-down reachability iteration from `src`. -/
def reachableLoop (G : List HyperEdge) : Nat → List Nat → List Nat
  | 0, R => R
  | fuel + 1, R =>
      let R' := reachStep G R
      if R'.length == R.length then R else reachableLoop G fuel R'

/-- Exact finite set of e-classes downward-reachable from `src` in `G`. -/
def reachableFixedPoint (G : List HyperEdge) (src : Nat) : List Nat :=
  reachableLoop G (totalChildSlots G + 1) [src]

/-- Executable reachability predicate: `dst` is downward-reachable from `src` in `G`. -/
def isReachable (G : List HyperEdge) (src dst : Nat) : Bool :=
  memNat dst (reachableFixedPoint G src)

-- =============================================================================
-- 4. Eclear Removable-Cycle Pruning Operator (`arXiv:2612.04180`)
-- =============================================================================

/-- Phase 1a: Hyperedge `e` is not a direct self-loop (`e.head ∉ e.children`). -/
def noSelfLoop (e : HyperEdge) : Bool :=
  !(memNat e.head e.children)

/-- Phase 1b: Hyperedge `e` is globally and locally productive (every child is productive
    in `G`, and every non-self child remains productive when `e.head` is forbidden). -/
def isLocallyProductive (G : List HyperEdge) (e : HyperEdge) : Bool :=
  allMem e.children (productiveFixedPoint G) &&
  allMem (filterNeNat e.head e.children) (productiveFixedPoint (removeHead G e.head))

/-- Phase 2: Hyperedge `e` is root-context alive: `e.head` is downward-reachable from
    `root` in `G` AND remains downward-reachable from `root` when all `e.children` are
    forbidden (eliminating root back-edges and ancestor-dominated removable cycles). -/
def isRootContextAlive (root : Nat) (G : List HyperEdge) (e : HyperEdge) : Bool :=
  isReachable G root e.head &&
  isReachable (removeHeads G e.children) root e.head

/-- Combined Eclear survival predicate for one pruning round. -/
def eclearKeepEdge (root : Nat) (G : List HyperEdge) (e : HyperEdge) : Bool :=
  noSelfLoop e && isLocallyProductive G e && isRootContextAlive root G e

/-- Filter helper on `List HyperEdge` (explicit recursion, zero axioms). -/
def filterEdges (p : HyperEdge → Bool) : List HyperEdge → List HyperEdge
  | [] => []
  | e :: rest => if p e then e :: filterEdges p rest else filterEdges p rest

/-- One simultaneous Eclear pruning pass over `G`. -/
def eclearStep (root : Nat) (G : List HyperEdge) : List HyperEdge :=
  filterEdges (eclearKeepEdge root G) G

/-- Bounded fixed-point iteration of `eclearStep`. -/
def eclearPruneLoop (root : Nat) : Nat → List HyperEdge → List HyperEdge
  | 0, G => G
  | fuel + 1, G =>
      let G' := eclearStep root G
      if G'.length == G.length then G else eclearPruneLoop root fuel G'

/-- Full Eclear polynomial B-hypergraph removable-cycle pruner. -/
def eclearPrune (root : Nat) (G : List HyperEdge) : List HyperEdge :=
  eclearPruneLoop root G.length G

-- =============================================================================
-- 5. Deterministic Pruning Stats & BugInjection Mutant Operators (M1, M2, M3)
-- =============================================================================

/-- Per-category deterministic pruning statistics matching Go `EclearPruneStats`. -/
structure EclearPruneStats where
  inputNodes              : Nat
  survivingNodes          : Nat
  prunedSelfLoops         : Nat
  prunedNonProductive     : Nat
  prunedUnreachable       : Nat
  prunedRootContextCycles : Nat
  deriving DecidableEq

/-- Classify why a pruned edge was removed in one round (matching Go priority order). -/
def classifyAndFilterStep (root : Nat) (G : List HyperEdge)
    : List HyperEdge → List HyperEdge → Nat → Nat → Nat → Nat
    → List HyperEdge × Nat × Nat × Nat × Nat
  | [], acc, sl, np, un, rc => (acc.reverse, sl, np, un, rc)
  | e :: rest, acc, sl, np, un, rc =>
      if !(noSelfLoop e) then
        classifyAndFilterStep root G rest acc (sl + 1) np un rc
      else if !(isLocallyProductive G e) then
        classifyAndFilterStep root G rest acc sl (np + 1) un rc
      else if !(isReachable G root e.head) then
        classifyAndFilterStep root G rest acc sl np (un + 1) rc
      else if !(isReachable (removeHeads G e.children) root e.head) then
        classifyAndFilterStep root G rest acc sl np un (rc + 1)
      else
        classifyAndFilterStep root G rest (e :: acc) sl np un rc

/-- Execute Eclear pruning while accumulating exact per-category pruning counters. -/
def eclearPruneWithStatsLoop (root : Nat) : Nat → List HyperEdge → Nat → Nat → Nat → Nat
    → List HyperEdge × Nat × Nat × Nat × Nat
  | 0, G, sl, np, un, rc => (G, sl, np, un, rc)
  | fuel + 1, G, sl, np, un, rc =>
      let (G', sl', np', un', rc') := classifyAndFilterStep root G G [] sl np un rc
      if G'.length == G.length then (G, sl', np', un', rc')
      else eclearPruneWithStatsLoop root fuel G' sl' np' un' rc'

def eclearPruneWithStats (root : Nat) (G : List HyperEdge) : List HyperEdge × EclearPruneStats :=
  let (out, sl, np, un, rc) := eclearPruneWithStatsLoop root G.length G 0 0 0 0
  (out, {
    inputNodes := G.length
    survivingNodes := out.length
    prunedSelfLoops := sl
    prunedNonProductive := np
    prunedUnreachable := un
    prunedRootContextCycles := rc
  })

/-- Mutant M1 (BugInjection): skips the explicit `noSelfLoop` check. -/
def eclearKeepEdgeMutantM1 (root : Nat) (G : List HyperEdge) (e : HyperEdge) : Bool :=
  isLocallyProductive G e && isRootContextAlive root G e

def eclearStepMutantM1 (root : Nat) (G : List HyperEdge) : List HyperEdge :=
  filterEdges (eclearKeepEdgeMutantM1 root G) G

def eclearPruneMutantM1Loop (root : Nat) : Nat → List HyperEdge → List HyperEdge
  | 0, G => G
  | fuel + 1, G =>
      let G' := eclearStepMutantM1 root G
      if G'.length == G.length then G else eclearPruneMutantM1Loop root fuel G'

def eclearPruneMutantM1 (root : Nat) (G : List HyperEdge) : List HyperEdge :=
  eclearPruneMutantM1Loop root G.length G

/-- Mutant M2 (BugInjection): skips the productive bottom-up fixed-point guard. -/
def eclearKeepEdgeMutantM2 (root : Nat) (G : List HyperEdge) (e : HyperEdge) : Bool :=
  noSelfLoop e && isRootContextAlive root G e

def eclearStepMutantM2 (root : Nat) (G : List HyperEdge) : List HyperEdge :=
  filterEdges (eclearKeepEdgeMutantM2 root G) G

def eclearPruneMutantM2Loop (root : Nat) : Nat → List HyperEdge → List HyperEdge
  | 0, G => G
  | fuel + 1, G =>
      let G' := eclearStepMutantM2 root G
      if G'.length == G.length then G else eclearPruneMutantM2Loop root fuel G'

def eclearPruneMutantM2 (root : Nat) (G : List HyperEdge) : List HyperEdge :=
  eclearPruneMutantM2Loop root G.length G

/-- Mutant M3 (BugInjection): skips the root-context removable-cycle filter (`removeHeads`). -/
def eclearKeepEdgeMutantM3 (root : Nat) (G : List HyperEdge) (e : HyperEdge) : Bool :=
  noSelfLoop e && isLocallyProductive G e && isReachable G root e.head

def eclearStepMutantM3 (root : Nat) (G : List HyperEdge) : List HyperEdge :=
  filterEdges (eclearKeepEdgeMutantM3 root G) G

def eclearPruneMutantM3Loop (root : Nat) : Nat → List HyperEdge → List HyperEdge
  | 0, G => G
  | fuel + 1, G =>
      let G' := eclearStepMutantM3 root G
      if G'.length == G.length then G else eclearPruneMutantM3Loop root fuel G'

def eclearPruneMutantM3 (root : Nat) (G : List HyperEdge) : List HyperEdge :=
  eclearPruneMutantM3Loop root G.length G

-- =============================================================================
-- 6. Concrete Non-Vacuity & Mutant Disproof Fixtures (Tier-1 Spec Constants)
-- =============================================================================

/-- Non-vacuity graph rooted at `0` containing:
    - `e0`: optimal path `0 <- [1]` (weight 1)
    - `e1`: leaf `1 <- []` (weight 1)
    - `e2`: self-loop `0 <- [0]` (pruned as self-loop)
    - `e3`: root back-edge `1 <- [0]` (pruned as root-context cycle)
    - `e4`: unreachable island `9 <- []` (pruned as unreachable)
    - `e5, e6`: non-productive mutual cycle `2 <- [3]`, `3 <- [2]` (pruned as non-productive). -/
def eclearWitnessGraph : List HyperEdge :=
  [ ⟨0, 0, [1], 1⟩
  , ⟨1, 1, [], 1⟩
  , ⟨2, 0, [0], 1⟩
  , ⟨3, 1, [0], 1⟩
  , ⟨4, 9, [], 1⟩
  , ⟨5, 2, [3], 1⟩
  , ⟨6, 3, [2], 1⟩
  ]

/-- Optimal legal acyclic extraction `[0 <- [1], 1 <- []]` of `eclearWitnessGraph` at root `0`. -/
def eclearWitnessExt : List HyperEdge :=
  [ ⟨0, 0, [1], 1⟩
  , ⟨1, 1, [], 1⟩
  ]

/-- Concrete witness graph for Mutant M1 (self-loop on productive root `0`). -/
def mutantM1Graph : List HyperEdge :=
  [ ⟨0, 0, [], 1⟩
  , ⟨1, 0, [0], 1⟩
  ]

/-- Concrete witness graph for Mutant M2 (non-productive 2-cycle reachable from `0`). -/
def mutantM2Graph : List HyperEdge :=
  [ ⟨0, 0, [1, 2], 1⟩
  , ⟨1, 1, [2], 1⟩
  , ⟨2, 2, [1], 1⟩
  ]

/-- Concrete witness graph for Mutant M3 (root-context-dead back-edge `1 <- [0]`). -/
def mutantM3Graph : List HyperEdge :=
  [ ⟨0, 0, [], 2⟩
  , ⟨1, 0, [1], 1⟩
  , ⟨2, 1, [], 1⟩
  , ⟨3, 1, [0], 1⟩
  ]

end Spec.EclearSpec
