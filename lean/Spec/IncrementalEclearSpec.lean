/-
  Spec/IncrementalEclearSpec.lean — Tier-1 Pure-Init Lean 4.37.0 Specification for
  v1.5.0 Online Incremental & Decremental (DRed-Safe) Eclear-Fused Extraction
  (`arXiv:2612.04180`, dual-layer `EclearMaintainer` + `Extractor` cycle/domination pruning).

  All statement-level definitions, dynamic transition operators, Layer-2 cost/pruning
  predicates, and non-vacuity / dynamic BugInjection mutant fixtures live strictly in
  this Tier-1 `Spec/` module so Palomar Kernel #6 (`#trusted_closure`) certifies `0`
  smuggled constants outside Tier-1 `Spec/`.

  Axiom footprint: LITERALLY ZERO AXIOMS (`permitted_axioms = []`: 0 `propext`,
  0 `Classical.choice`, 0 `Quot.sound`, 0 `sorryAx`, 0 `native_decide`, 0 Mathlib).
-/
import Spec.EclearSpec

namespace Spec.IncrementalEclearSpec

open Spec.EclearSpec

-- =============================================================================
-- 1. Hypergraph Inclusion, Equivalence & Dynamic Delta Operators
-- =============================================================================

/-- Hypergraph membership inclusion: every edge in `G1` occurs in `G2`. -/
def EdgesSubset (G1 G2 : List HyperEdge) : Prop :=
  ∀ e, e ∈ G1 → e ∈ G2

/-- Extensional hypergraph set equivalence (ignoring list order/multiplicity). -/
def EdgesEquiv (G1 G2 : List HyperEdge) : Prop :=
  ∀ e, e ∈ G1 ↔ e ∈ G2

/-- Total zero-axiom boolean equality test on `List Nat` (explicit nested match, 0 axioms). -/
def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then natListEq xs ys else false

/-- Total zero-axiom boolean equality test on `HyperEdge`. -/
def edgeEq (a b : HyperEdge) : Bool :=
  (a.id == b.id) && (a.head == b.head) && natListEq a.children b.children && (a.weight == b.weight)

/-- Total zero-axiom boolean membership test for `HyperEdge` in `List HyperEdge`. -/
def memEdge (e : HyperEdge) : List HyperEdge → Bool
  | [] => false
  | x :: rest => if edgeEq e x then true else memEdge e rest

/-- Remove all hyperedges occurring in deletion set `D` from `G` (`G \ D`). -/
def removeEdges (G D : List HyperEdge) : List HyperEdge :=
  match G with
  | [] => []
  | e :: rest => if memEdge e D then removeEdges rest D else e :: removeEdges rest D

/-- Tier-2B Monotone Pure-Shrink operator: re-prune strictly starting from
    `eclearPrune root G \ D` instead of rescanning previously pruned edges. -/
def pureShrinkPrune (root : Nat) (G D : List HyperEdge) : List HyperEdge :=
  eclearPrune root (removeEdges (eclearPrune root G) D)

/-- Tier-1 Irrelevance predicate: no edge whose head is downward-reachable from `root`
    in either `G` or `G'` changed membership across the transition `G → G'`. -/
def IsIrrelevantDelta (root : Nat) (G G' : List HyperEdge) : Prop :=
  ∀ e, (ReachableIn G root e.head ∨ ReachableIn G' root e.head) → (e ∈ G ↔ e ∈ G')

/-- DRed Class Split endpoint remapping: when class `oldC` splits and edges/children listed
    in `movedHeadIDs` / `movedChildIdx` migrate to fresh class `newC`, a previously pruned
    class-level self-loop (`oldC -> [oldC]`) can un-loop into (`oldC -> [newC]` or `newC -> [oldC]`). -/
def splitRemapHead (oldC newC : Nat) (movedIDs : List Nat) (e : HyperEdge) : HyperEdge :=
  if e.head == oldC && memNat e.id movedIDs then
    { e with head := newC }
  else
    e

def splitGraphHeads (oldC newC : Nat) (movedIDs : List Nat) : List HyperEdge → List HyperEdge
  | [] => []
  | e :: rest => splitRemapHead oldC newC movedIDs e :: splitGraphHeads oldC newC movedIDs rest

-- =============================================================================
-- 2. Layer-2 Extractor Strictly-Superior Cost Model & Retraction-Safe Pruning
-- =============================================================================

/-- Strict superiority contract for `Extractor` cost functions (`extract.go`):
    every composite hyperedge (`e.children ≠ []`) strictly exceeds every child's cost. -/
def StrictSuperiorCost (costFn : HyperEdge → (Nat → Nat) → Nat) : Prop :=
  ∀ (e : HyperEdge) (v : Nat → Nat),
    e.children ≠ [] → ∀ c, c ∈ e.children → v c < costFn e v

/-- Upper-bound optimality (Knuth-Dijkstra fixpoint property): no active hyperedge in `G`
    strictly improves its owning class's recorded optimal cost `best`. -/
def IsCostFixpoint (G : List HyperEdge) (costFn : HyperEdge → (Nat → Nat) → Nat)
    (best : Nat → Nat) : Prop :=
  ∀ e, e ∈ G → best e.head ≤ costFn e best

/-- Layer-2 online skip condition in `Extractor` (`extract.go`):
    either an e-class self-loop (`e.head ∈ e.children`) or a child-dominated composite
    edge (`∃ c ∈ e.children, best e.head ≤ best c`). -/
def ExtractorCanSkip (best : Nat → Nat) (e : HyperEdge) : Prop :=
  e.head ∈ e.children ∨ ∃ c, c ∈ e.children ∧ best e.head ≤ best c

-- =============================================================================
-- 3. Concrete Tier-1 Non-Vacuity & Dynamic BugInjection Mutant Fixtures
-- =============================================================================

/-- Dynamic witness base graph rooted at `0` containing:
    - `e0`: `0 <- [1]` (surviving)
    - `e1`: `1 <- []` (surviving leaf)
    - `e2`: `0 <- [0]` (self-loop, pruned)
    - `e3`: `1 <- [0]` (root back-edge, pruned)
    - `e4`: `9 <- []` (unreachable island, pruned)
    - `e5`: `0 <- []` (surviving cheap leaf, target for pure shrink deletion). -/
def dynWitnessBase : List HyperEdge :=
  [ ⟨0, 0, [1], 1⟩
  , ⟨1, 1, [], 1⟩
  , ⟨2, 0, [0], 1⟩
  , ⟨3, 1, [0], 1⟩
  , ⟨4, 9, [], 1⟩
  , ⟨5, 0, [], 1⟩
  ]

/-- Deletion set removing `e5` (`0 <- []`) and already-pruned `e2` (`0 <- [0]`). -/
def dynWitnessDelete : List HyperEdge :=
  [ ⟨5, 0, [], 1⟩
  , ⟨2, 0, [0], 1⟩
  ]

/-- Pre-split graph where class `0` holds root `e0 = (0 <- [1])`, leaf `e1 = (1 <- [])`,
    and self-loop `e2 = (0 <- [0])` (merged from `x == f(x)`). -/
def splitPreGraph : List HyperEdge :=
  [ ⟨0, 0, [1], 1⟩
  , ⟨1, 1, [], 1⟩
  , ⟨2, 0, [0], 1⟩
  ]

/-- Post-split graph after DRed retracts the union `0 == f(0)`, moving edge `e2`'s head
    to class `2` (`2 <- [0]`) while adding root link `e3 = (0 <- [2])` — or equivalently
    splitting class `1` where `e2 = (1 <- [1])` un-loops into `(2 <- [1])` reachable from `0`! -/
def splitUnloopPreGraph : List HyperEdge :=
  [ ⟨0, 0, [1], 1⟩
  , ⟨1, 1, [], 1⟩
  , ⟨2, 1, [1], 1⟩
  ]

def splitUnloopPostGraph : List HyperEdge :=
  [ ⟨0, 0, [2], 1⟩
  , ⟨1, 1, [], 1⟩
  , ⟨2, 2, [1], 1⟩
  ]

/-- Dynamic Mutant M1 (BugInjection): stale self-loop cache after DRed split forgets
    to clear the pre-split self-loop mark on edge `id = 2`, falsely filtering it out
    even after split un-looped `⟨2, 2, [1], 1⟩`. -/
def mutantStaleSelfLoopAfterSplit (root : Nat) (Gpre Gpost : List HyperEdge) : List HyperEdge :=
  let staleLoopIDs := (filterEdges (fun e => !(noSelfLoop e)) Gpre).map (fun e => e.id)
  eclearPrune root (filterEdges (fun e => !(memNat e.id staleLoopIDs)) Gpost)

/-- Dynamic Mutant M2 (BugInjection): applies monotone shrink (`eclearPrune root G ++ A`)
    on an edge insertion `A` without reviving previously pruned non-productive edges. -/
def insertRevivalPreGraph : List HyperEdge :=
  [ ⟨0, 0, [1], 1⟩
  , ⟨1, 1, [2], 1⟩
  ]

def insertRevivalAdded : List HyperEdge :=
  [ ⟨2, 2, [], 1⟩ ]

def mutantMissedRevivalAfterInsert (root : Nat) (Gpre Gadded : List HyperEdge) : List HyperEdge :=
  eclearPrune root (eclearPrune root Gpre ++ Gadded)

/-- Simple AST-size cost function (`1 + sum(child costs)`) for Layer-2 witness fixtures. -/
def sumChildCosts (v : Nat → Nat) : List Nat → Nat
  | [] => 0
  | c :: rest => v c + sumChildCosts v rest

def astSizeCostFn (e : HyperEdge) (v : Nat → Nat) : Nat :=
  1 + sumChildCosts v e.children

/-- Dynamic Mutant M3 (BugInjection): Layer-2 `Extractor` keeps stale `pruneFlagDominated`
    mask on edge `e1 = ⟨1, 0, [1], 1⟩` (cost 2) after deleting cheap witness `e0 = ⟨0, 0, [], 1⟩`
    (cost 1), leaving class `0` with no unmasked active witness! -/
def domPreGraph : List HyperEdge :=
  [ ⟨0, 0, [], 1⟩
  , ⟨1, 0, [1], 1⟩
  , ⟨2, 1, [], 1⟩
  ]

def domPostGraph : List HyperEdge :=
  [ ⟨1, 0, [1], 1⟩
  , ⟨2, 1, [], 1⟩
  ]

def domPreBest : Nat → Nat
  | 0 => 1
  | 1 => 1
  | _ => 99

def mutantStaleDominationFilter (bestPre : Nat → Nat) (Gpost : List HyperEdge) : List HyperEdge :=
  filterEdges (fun e =>
    match e.children with
    | [] => true
    | c :: _ => bestPre c < bestPre e.head) Gpost

end Spec.IncrementalEclearSpec
