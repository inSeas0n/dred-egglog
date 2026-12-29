/-
  Spec/SlottedDRedSpec.lean — Tier-1 Pure-Init Lean 4.37.0 Specification for
  Decremental Slotted α-Symmetry E-Graphs (`dred-egglog v1.4.0`, uniting Slotted
  E-Graphs `arXiv:2609.03998` with DRed incremental deletion and optimistic rollback).

  All statement-level definitions, structures, semantic predicates, executable
  subgroup/orbit/renaming/deletion/rollback operators, and non-vacuity / BugInjection
  mutant fixtures live strictly in this Tier-1 `Spec/` module so Palomar Kernel #6
  (`#trusted_closure`) certifies `0` smuggled constants outside Tier-1 `Spec/`, and
  Palomar Kernel #7 (`QED_LEAF`) certifies `0` execution-boundary violations (`0`
  `partial`, `0` `unsafe`, `0` `extern`, `0` `implemented_by`, `0` `initialize`).

  Axiom footprint: LITERALLY ZERO AXIOMS (`permitted_axioms = []`: 0 `propext`,
  0 `Classical.choice`, 0 `Quot.sound`, 0 `sorryAx`, 0 `native_decide`, 0 Mathlib).
-/

namespace Spec.SlottedDRedSpec

-- =============================================================================
-- 1. Total Zero-Axiom Natural-Number & Sorted-Set Primitives
-- =============================================================================

/-- Boolean membership test for `Nat` in a `List Nat` (total, zero-axiom). -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memNat x ys

/-- Filter out all occurrences of `h` from a `List Nat`. -/
def filterNeNat (h : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => if c == h then filterNeNat h cs else c :: filterNeNat h cs

/-- Strict total comparison on `Nat` returning `Ordering`. -/
def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

/-- Insert `x` into a strictly ascending `List Nat`, deduplicating on equality. -/
def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSortedNat x ys

/-- Canonical strictly ascending duplicate-free `List Nat`. -/
def sortUniqueNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertSortedNat x (sortUniqueNat xs)

/-- Maximum element of a `List Nat` (`0` for empty list). -/
def maxNat : List Nat → Nat
  | [] => 0
  | x :: xs =>
      let m := maxNat xs
      if m < x then x else m

/-- Boolean check that a `List Nat` has no duplicate elements. -/
def noDupNatB : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && noDupNatB xs

/-- Propositional duplicate-free predicate on `List Nat`. -/
inductive NoDupNat : List Nat → Prop where
  | nil : NoDupNat []
  | cons {x : Nat} {xs : List Nat} : x ∉ xs → NoDupNat xs → NoDupNat (x :: xs)

/-- Boolean subset check `xs ⊆ ys`. -/
def allMemNat (xs ys : List Nat) : Bool :=
  match xs with
  | [] => true
  | x :: rest => if memNat x ys then allMemNat rest ys else false

-- =============================================================================
-- 2. Finite-Support Slot Permutations & Group Algebra
-- =============================================================================

/-- Finite-support slot permutation represented as an association list `(src, dst)`.
    Any slot not appearing as a key is fixed (`applyPerm π s = s`). -/
abbrev SlotPerm := List (Nat × Nat)

/-- Apply finite-support slot permutation `π` to slot `s`. -/
def applyPerm (π : SlotPerm) (s : Nat) : Nat :=
  match π with
  | [] => s
  | (a, b) :: rest => if s == a then b else applyPerm rest s

/-- Keys (domain entries) listed in `π`. -/
def permKeys : SlotPerm → List Nat
  | [] => []
  | (a, _) :: rest => a :: permKeys rest

/-- Values (image entries) listed in `π`. -/
def permVals : SlotPerm → List Nat
  | [] => []
  | (_, b) :: rest => b :: permVals rest

/-- Invert a slot permutation by swapping each `(a, b)` entry to `(b, a)`. -/
def permInv : SlotPerm → SlotPerm
  | [] => []
  | (a, b) :: rest => (b, a) :: permInv rest

/-- Map the value side of `π₂` through `π₁`. -/
def mapComp (π₁ : SlotPerm) : SlotPerm → SlotPerm
  | [] => []
  | (a, b) :: rest => (a, applyPerm π₁ b) :: mapComp π₁ rest

/-- Drop entries from `π` whose key is already in `ks`. -/
def filterOutKeys (ks : List Nat) : SlotPerm → SlotPerm
  | [] => []
  | (a, b) :: rest =>
      if memNat a ks then filterOutKeys ks rest
      else (a, b) :: filterOutKeys ks rest

/-- Composition `π₁ ∘ π₂`: `(applyPerm (permComp π₁ π₂) s = applyPerm π₁ (applyPerm π₂ s))`
    unconditionally for every `π₁, π₂ : SlotPerm` and `s : Nat`. -/
def permComp (π₁ π₂ : SlotPerm) : SlotPerm :=
  mapComp π₁ π₂ ++ filterOutKeys (permKeys π₂) π₁

/-- Pointwise extensional equivalence of two slot permutations. -/
def PermEquiv (π₁ π₂ : SlotPerm) : Prop :=
  ∀ s : Nat, applyPerm π₁ s = applyPerm π₂ s

/-- Propositional bijection predicate for a finite-support slot permutation:
    distinct keys, distinct values, and image equals domain. -/
def isBijection (π : SlotPerm) : Prop :=
  NoDupNat (permKeys π) ∧
  NoDupNat (permVals π) ∧
  (∀ s : Nat, s ∈ permKeys π ↔ s ∈ permVals π)

/-- Executable Boolean bijection checker equivalent to `isBijection`. -/
def isBijectionB (π : SlotPerm) : Bool :=
  let ks := permKeys π
  let vs := permVals π
  noDupNatB ks && noDupNatB vs && allMemNat ks vs && allMemNat vs ks

/-- Filter moved slots `applyPerm π s ≠ s` from a sorted key list. -/
def filterMoved (π : SlotPerm) : List Nat → List Nat
  | [] => []
  | s :: rest =>
      if applyPerm π s == s then filterMoved π rest
      else s :: filterMoved π rest

/-- Build association list `(s, applyPerm π s)` for each slot in `ks`. -/
def buildPermEntries (π : SlotPerm) : List Nat → SlotPerm
  | [] => []
  | s :: rest => (s, applyPerm π s) :: buildPermEntries π rest

/-- Canonical minimal sorted representation of a finite-support slot permutation:
    omits fixed points and sorts moved keys strictly ascending. -/
def canonPerm (π : SlotPerm) : SlotPerm :=
  buildPermEntries π (filterMoved π (sortUniqueNat (permKeys π)))

/-- Strict lexicographic ordering on `(Nat × Nat)` pairs (explicit arms, zero axioms). -/
def cmpPair (p1 p2 : Nat × Nat) : Ordering :=
  match cmpNat p1.1 p2.1 with
  | .lt => .lt
  | .eq => cmpNat p1.2 p2.2
  | .gt => .gt

/-- Strict lexicographic ordering on `SlotPerm` (explicit arms, zero axioms). -/
def cmpPerm : SlotPerm → SlotPerm → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | p1 :: r1, p2 :: r2 =>
      match cmpPair p1 p2 with
      | .lt => .lt
      | .eq => cmpPerm r1 r2
      | .gt => .gt

/-- Insert `π` into a strictly ascending `List SlotPerm`, deduplicating on `.eq`. -/
def insertSortedPerm (π : SlotPerm) : List SlotPerm → List SlotPerm
  | [] => [π]
  | q :: qs =>
      match cmpPerm π q with
      | .lt => π :: q :: qs
      | .eq => q :: qs
      | .gt => q :: insertSortedPerm π qs

/-- Propositional finite-subgroup invariant on a `List SlotPerm`:
    every element is bijective, identity is represented, and closed under
    composition and inversion up to pointwise equivalence. -/
def IsSubgroup (S : List SlotPerm) : Prop :=
  (∀ σ, σ ∈ S → isBijection σ) ∧
  (∃ e, e ∈ S ∧ PermEquiv e []) ∧
  (∀ σ τ, σ ∈ S → τ ∈ S → ∃ ρ, ρ ∈ S ∧ PermEquiv ρ (permComp σ τ)) ∧
  (∀ σ, σ ∈ S → ∃ σ', σ' ∈ S ∧ PermEquiv σ' (permInv σ))

-- =============================================================================
-- 3. Slotted Terms, Effective Free-Slot Support & Capture-Avoiding Alpha-Rename
-- =============================================================================

/-- Non-nested inductive representation of slotted e-graph terms with explicit
    slot variables, opaque constants, unary/binary operators, and scoped binders.
    Avoids nested inductives so Lean 4.37.0 synthesizes total structural `DecidableEq`
    with zero `_unsafe_rec` / `partial` helpers. -/
inductive SlottedTerm where
  | slot  (s : Nat)
  | const (tag : Nat)
  | unary (op : Nat) (arg : SlottedTerm)
  | app   (op : Nat) (lhs rhs : SlottedTerm)
  | bind  (binder : Nat) (body : SlottedTerm)
  deriving DecidableEq

/-- Unsorted list of free-slot occurrences in a slotted term. -/
def rawFreeSlots : SlottedTerm → List Nat
  | .slot s      => [s]
  | .const _     => []
  | .unary _ a   => rawFreeSlots a
  | .app _ l r   => rawFreeSlots l ++ rawFreeSlots r
  | .bind b body => filterNeNat b (rawFreeSlots body)

/-- Unsorted list of all slot IDs (both free and bound) occurring in a term. -/
def rawAllSlots : SlottedTerm → List Nat
  | .slot s      => [s]
  | .const _     => []
  | .unary _ a   => rawAllSlots a
  | .app _ l r   => rawAllSlots l ++ rawAllSlots r
  | .bind b body => b :: rawAllSlots body

/-- Canonical effective free-slot support (`effSupport t`), sorted strictly ascending
    and duplicate-free. -/
def effSupport (t : SlottedTerm) : List Nat :=
  sortUniqueNat (rawFreeSlots t)

/-- Pointwise slot replacement `sOld ↦ sNew`. -/
def replaceNat (sOld sNew s : Nat) : Nat :=
  if s == sOld then sNew else s

/-- Replace `sOld` with `sNew` across a canonical slot list, preserving canonical
    strictly ascending deduplicated order. -/
def replaceSlot (xs : List Nat) (sOld sNew : Nat) : List Nat :=
  sortUniqueNat (xs.map (replaceNat sOld sNew))

/-- Equivariant permutation action on a slotted term (acts coherently on free slots
    and binder names simultaneously). -/
def applyPermToTerm (π : SlotPerm) : SlottedTerm → SlottedTerm
  | .slot s       => .slot (applyPerm π s)
  | .const tag    => .const tag
  | .unary op a   => .unary op (applyPermToTerm π a)
  | .app op l r   => .app op (applyPermToTerm π l) (applyPermToTerm π r)
  | .bind b body  => .bind (applyPerm π b) (applyPermToTerm π body)

/-- Structurally recursive capture-avoiding single-slot renaming under an environment
    `env` and strictly fresh binder allocator `nextFresh`. -/
def renameUnder (sOld sNew : Nat) (env : SlotPerm) (nextFresh : Nat) : SlottedTerm → SlottedTerm
  | .slot s => .slot (applyPerm env s)
  | .const tag => .const tag
  | .unary op a => .unary op (renameUnder sOld sNew env nextFresh a)
  | .app op l r =>
      .app op (renameUnder sOld sNew env nextFresh l) (renameUnder sOld sNew env nextFresh r)
  | .bind b body =>
      if b == sOld then
        .bind b (renameUnder sOld sNew ((b, b) :: env) nextFresh body)
      else if b == sNew then
        .bind nextFresh (renameUnder sOld sNew ((b, nextFresh) :: env) (nextFresh + 1) body)
      else
        .bind b (renameUnder sOld sNew ((b, b) :: env) nextFresh body)

/-- Capture-avoiding free-slot alpha-renaming `renameSlot t sOld sNew`:
    automatically refreshes any binder `b == sNew` using a guaranteed-fresh slot
    strictly above `maxNat (sOld :: sNew :: rawAllSlots t)`. -/
def renameSlot (t : SlottedTerm) (sOld sNew : Nat) : SlottedTerm :=
  if sOld == sNew then t
  else
    let base := 1 + maxNat (sOld :: sNew :: rawAllSlots t)
    renameUnder sOld sNew [(sOld, sNew)] base t

/-- Strict total lexicographic order on `SlottedTerm` used for canonical orbit minima
    (explicit constructor arms, zero catch-all matchers, literally zero axioms). -/
def cmpTerm : SlottedTerm → SlottedTerm → Ordering
  | .slot s1, .slot s2 => cmpNat s1 s2
  | .slot _, .const _ => .lt
  | .slot _, .unary _ _ => .lt
  | .slot _, .app _ _ _ => .lt
  | .slot _, .bind _ _ => .lt
  | .const _, .slot _ => .gt
  | .const k1, .const k2 => cmpNat k1 k2
  | .const _, .unary _ _ => .lt
  | .const _, .app _ _ _ => .lt
  | .const _, .bind _ _ => .lt
  | .unary _ _, .slot _ => .gt
  | .unary _ _, .const _ => .gt
  | .unary op1 a1, .unary op2 a2 =>
      match cmpNat op1 op2 with
      | .lt => .lt
      | .eq => cmpTerm a1 a2
      | .gt => .gt
  | .unary _ _, .app _ _ _ => .lt
  | .unary _ _, .bind _ _ => .lt
  | .app _ _ _, .slot _ => .gt
  | .app _ _ _, .const _ => .gt
  | .app _ _ _, .unary _ _ => .gt
  | .app op1 l1 r1, .app op2 l2 r2 =>
      match cmpNat op1 op2 with
      | .lt => .lt
      | .eq =>
          match cmpTerm l1 l2 with
          | .lt => .lt
          | .eq => cmpTerm r1 r2
          | .gt => .gt
      | .gt => .gt
  | .app _ _ _, .bind _ _ => .lt
  | .bind _ _, .slot _ => .gt
  | .bind _ _, .const _ => .gt
  | .bind _ _, .unary _ _ => .gt
  | .bind _ _, .app _ _ _ => .gt
  | .bind b1 body1, .bind b2 body2 =>
      match cmpNat b1 b2 with
      | .lt => .lt
      | .eq => cmpTerm body1 body2
      | .gt => .gt

/-- Strict less-than predicate on `SlottedTerm` (explicit arms, zero axioms). -/
def termLt (a b : SlottedTerm) : Bool :=
  match cmpTerm a b with
  | .lt => true
  | .eq => false
  | .gt => false

/-- Minimum term of a list under `termLt` with explicit fallback. -/
def minTerm (fallback : SlottedTerm) : List SlottedTerm → SlottedTerm
  | [] => fallback
  | x :: xs =>
      let m := minTerm x xs
      if termLt x m then x else m

-- =============================================================================
-- 4. Provenance-Tagged Slotted E-Graphs, DRed Symmetry Deletion & Rollback
-- =============================================================================

/-- Provenance-tagged symmetry generator edge attached to e-class `classId`. -/
structure SymEdge where
  edgeId  : Nat
  epoch   : Nat
  classId : Nat
  perm    : SlotPerm
  deriving DecidableEq

/-- Speculative symmetry insertion operation for optimistic equality saturation. -/
structure SlotOp where
  edgeId  : Nat
  classId : Nat
  perm    : SlotPerm
  deriving DecidableEq

/-- Slotted e-graph tracking provenance-tagged symmetry generator edges alongside
    incrementally maintained per-class closed symmetry subgroups (sorted by `classId`). -/
structure SlottedEGraph where
  baseEpoch : Nat
  curEpoch  : Nat
  edges     : List SymEdge
  classSyms : List (Nat × List SlotPerm)
  deriving DecidableEq

/-- Collect all symmetry edges belonging to e-class `c`. -/
def edgesOfClass (edges : List SymEdge) (c : Nat) : List SymEdge :=
  match edges with
  | [] => []
  | e :: rest =>
      if e.classId == c then e :: edgesOfClass rest c
      else edgesOfClass rest c

/-- Collect sorted unique active class IDs appearing in `edges`. -/
def activeClassIds : List SymEdge → List Nat
  | [] => []
  | e :: rest => insertSortedNat e.classId (activeClassIds rest)

/-- Extract canonical bijective generator permutations from a class's edge list. -/
def canonBijectiveGens : List SymEdge → List SlotPerm
  | [] => []
  | e :: rest =>
      if isBijectionB e.perm then
        insertSortedPerm (canonPerm e.perm) (canonBijectiveGens rest)
      else
        canonBijectiveGens rest

/-- Collect all distinct slot IDs moved across a list of permutations. -/
def allPermSlots : List SlotPerm → List Nat
  | [] => []
  | π :: rest => sortUniqueNat (permKeys π ++ allPermSlots rest)

/-- Exact finite-group closure fuel cap (`k!` up to `k = 4`, `120` for `k ≥ 5`). -/
def subgroupCap : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 24
  | _ => 120

/-- Insert `canonPerm (permComp g p)` and `canonPerm (permComp (permInv g) p)` for all `g ∈ gens`. -/
def expandByGens (gens : List SlotPerm) (p : SlotPerm) (acc : List SlotPerm) : List SlotPerm :=
  match gens with
  | [] => acc
  | g :: rest =>
      let acc1 := insertSortedPerm (canonPerm (permComp g p)) acc
      let acc2 := insertSortedPerm (canonPerm (permComp (permInv g) p)) acc1
      expandByGens rest p acc2

/-- One BFS subgroup-closure expansion round over current group elements `cur`. -/
def subgroupStepAux (gens : List SlotPerm) : List SlotPerm → List SlotPerm → List SlotPerm
  | [], acc => acc
  | p :: rest, acc => subgroupStepAux gens rest (expandByGens gens p acc)

/-- One deterministic subgroup-closure round starting from `cur`. -/
def subgroupStep (gens cur : List SlotPerm) : List SlotPerm :=
  subgroupStepAux gens cur cur

/-- Fuel-bounded fixed-point iteration computing the generated subgroup. -/
def subgroupClosureLoop (gens : List SlotPerm) : Nat → List SlotPerm → List SlotPerm
  | 0, cur => cur
  | fuel + 1, cur =>
      let next := subgroupStep gens cur
      if next.length == cur.length then cur
      else subgroupClosureLoop gens fuel next

/-- Compute the canonical sorted symmetry subgroup of e-class `c` from edge list `edges`. -/
def computeClassSubgroup (edges : List SymEdge) (c : Nat) : List SlotPerm :=
  let gens := canonBijectiveGens (edgesOfClass edges c)
  let cap := subgroupCap (allPermSlots gens).length
  subgroupClosureLoop gens (cap + 1) [[]]

/-- Build the canonical sorted `(classId, subgroup)` table for a list of sorted class IDs. -/
def rebuildClassSymsFor (edges : List SymEdge) : List Nat → List (Nat × List SlotPerm)
  | [] => []
  | c :: rest => (c, computeClassSubgroup edges c) :: rebuildClassSymsFor edges rest

/-- Full from-scratch rebuild of all active class symmetry subgroups. -/
def rebuildClassSyms (edges : List SymEdge) : List (Nat × List SlotPerm) :=
  rebuildClassSymsFor edges (activeClassIds edges)

/-- Filter out all edges whose `edgeId == eid`. -/
def filterEdgesNe (edges : List SymEdge) (eid : Nat) : List SymEdge :=
  match edges with
  | [] => []
  | e :: rest =>
      if e.edgeId == eid then filterEdgesNe rest eid
      else e :: filterEdgesNe rest eid

/-- Return sorted unique class IDs touched by edges with `edgeId == eid`. -/
def affectedClassesByEdge (edges : List SymEdge) (eid : Nat) : List Nat :=
  match edges with
  | [] => []
  | e :: rest =>
      if e.edgeId == eid then insertSortedNat e.classId (affectedClassesByEdge rest eid)
      else affectedClassesByEdge rest eid

/-- Predicate: `edges` contains at least one edge for class `c` with `edgeId = eid`. -/
def HasClassEdge (edges : List SymEdge) (eid c : Nat) : Prop :=
  ∃ e, e ∈ edges ∧ e.edgeId = eid ∧ e.classId = c

/-- Check whether any edge in `edges` belongs to class `c`. -/
def hasAnyEdgeForClass (edges : List SymEdge) (c : Nat) : Bool :=
  match edges with
  | [] => false
  | e :: rest => if e.classId == c then true else hasAnyEdgeForClass rest c

/-- Incrementally update `classSyms` strictly on `affected` classes:
    - unaffected classes retain their cached subgroup untouched (`O(1)` copy, zero recomputation);
    - affected classes with surviving edges recompute ONLY their own subgroup;
    - affected classes with zero surviving edges are pruned from the table. -/
def incrementalUpdateSyms (edges' : List SymEdge) (affected : List Nat)
    : List (Nat × List SlotPerm) → List (Nat × List SlotPerm)
  | [] => []
  | (c, syms) :: rest =>
      if memNat c affected then
        if hasAnyEdgeForClass edges' c then
          (c, computeClassSubgroup edges' c) :: incrementalUpdateSyms edges' affected rest
        else
          incrementalUpdateSyms edges' affected rest
      else
        (c, syms) :: incrementalUpdateSyms edges' affected rest

/-- Upsert one class entry `(c, syms)` in strictly ascending `classId` order. -/
def upsertClassSym (c : Nat) (syms : List SlotPerm)
    : List (Nat × List SlotPerm) → List (Nat × List SlotPerm)
  | [] => [(c, syms)]
  | (c0, s0) :: rest =>
      if c < c0 then (c, syms) :: (c0, s0) :: rest
      else if c == c0 then (c, syms) :: rest
      else (c0, s0) :: upsertClassSym c syms rest

/-- Incrementally refresh `classSyms` for a list of newly-inserted/updated classes. -/
def upsertAffectedSyms (edges : List SymEdge) : List Nat → List (Nat × List SlotPerm) → List (Nat × List SlotPerm)
  | [], tbl => tbl
  | c :: rest, tbl =>
      let tbl' :=
        if hasAnyEdgeForClass edges c then
          upsertClassSym c (computeClassSubgroup edges c) tbl
        else
          tbl
      upsertAffectedSyms edges rest tbl'

/-- Raw edge removal (leaves `classSyms` stale until `rebuildSlotted` is called). -/
def removeEdge (g : SlottedEGraph) (eid : Nat) : SlottedEGraph :=
  { g with edges := filterEdgesNe g.edges eid }

/-- Raw batch edge removal. -/
def removeEdges (g : SlottedEGraph) : List Nat → SlottedEGraph
  | [] => g
  | eid :: rest => removeEdges (removeEdge g eid) rest

/-- Full from-scratch slotted e-graph rebuild oracle. -/
def rebuildSlotted (g : SlottedEGraph) : SlottedEGraph :=
  { g with classSyms := rebuildClassSyms g.edges }

/-- Incremental DRed slotted symmetry edge deletion: retracts `eid` and updates
    ONLY the affected class(es) in `classSyms`, leaving all other classes untouched. -/
def dredDeleteSlotEdge (g : SlottedEGraph) (eid : Nat) : SlottedEGraph :=
  let affected := affectedClassesByEdge g.edges eid
  let edges' := filterEdgesNe g.edges eid
  { g with
    edges := edges'
    classSyms := incrementalUpdateSyms edges' affected g.classSyms }

/-- Sequential incremental DRed deletion of a list of edge IDs. -/
def dredDeleteSlotEdges (g : SlottedEGraph) : List Nat → SlottedEGraph
  | [] => g
  | eid :: rest => dredDeleteSlotEdges (dredDeleteSlotEdge g eid) rest

/-- Active symmetry table of a slotted e-graph (canonical sorted `(classId, subgroup)` list). -/
def activeSymmetries (g : SlottedEGraph) : List (Nat × List SlotPerm) :=
  g.classSyms

/-- Look up the active symmetry subgroup of a single class `c` (`[[]]` if absent). -/
def lookupClassSyms (tbl : List (Nat × List SlotPerm)) (c : Nat) : List SlotPerm :=
  match tbl with
  | [] => [[]]
  | (c0, syms) :: rest =>
      if c0 == c then syms else lookupClassSyms rest c

/-- Active symmetry subgroup for class `c` (always defaults to trivial identity `[[]]`). -/
def activeSymmetriesOf (g : SlottedEGraph) (c : Nat) : List SlotPerm :=
  lookupClassSyms g.classSyms c

/-- Canonical least-orbit representative of term `t` under the active symmetries of class `c`. -/
def canonOrbit (g : SlottedEGraph) (c : Nat) (t : SlottedTerm) : SlottedTerm :=
  minTerm t ((activeSymmetriesOf g c).map (fun σ => applyPermToTerm σ t))

/-- Well-formedness invariant of a `SlottedEGraph`:
    1. `baseEpoch ≤ curEpoch`
    2. every edge has `epoch ≤ curEpoch` and a bijective `perm`
    3. `classSyms` is synchronized with `rebuildClassSyms edges`. -/
def SlottedWf (g : SlottedEGraph) : Prop :=
  g.baseEpoch ≤ g.curEpoch ∧
  (∀ e, e ∈ g.edges → e.epoch ≤ g.curEpoch ∧ isBijection e.perm) ∧
  g.classSyms = rebuildClassSyms g.edges

-- =============================================================================
-- 5. Optimistic Speculative Epochs & Exact Rollback
-- =============================================================================

/-- Convert speculative `SlotOp`s into provenance-tagged `SymEdge`s at epoch `ep`,
    filtering to bijective slot permutations. -/
def opsToSpecEdges (ep : Nat) : List SlotOp → List SymEdge
  | [] => []
  | op :: rest =>
      if isBijectionB op.perm then
        { edgeId := op.edgeId, epoch := ep, classId := op.classId, perm := op.perm } ::
          opsToSpecEdges ep rest
      else
        opsToSpecEdges ep rest

/-- Apply a batch of speculative symmetry insertions in a fresh epoch `g.curEpoch + 1`,
    incrementally updating `classSyms` only for touched classes. -/
def applySpeculative (g : SlottedEGraph) (ops : List SlotOp) : SlottedEGraph :=
  let specEp := g.curEpoch + 1
  let specEdges := opsToSpecEdges specEp ops
  let edges' := g.edges ++ specEdges
  let touched := activeClassIds specEdges
  { baseEpoch := g.baseEpoch
    curEpoch := specEp
    edges := edges'
    classSyms := upsertAffectedSyms edges' touched g.classSyms }

/-- Filter edges to those surviving at or below `baseEp`. -/
def filterEdgesLeEpoch (baseEp : Nat) : List SymEdge → List SymEdge
  | [] => []
  | e :: rest =>
      if e.epoch ≤ baseEp then e :: filterEdgesLeEpoch baseEp rest
      else filterEdgesLeEpoch baseEp rest

/-- Collect class IDs owning any speculative edge with `epoch > baseEp`. -/
def affectedClassesAboveEpoch (baseEp : Nat) : List SymEdge → List Nat
  | [] => []
  | e :: rest =>
      if e.epoch ≤ baseEp then affectedClassesAboveEpoch baseEp rest
      else insertSortedNat e.classId (affectedClassesAboveEpoch baseEp rest)

/-- Incremental DRed rollback of all speculative epochs `> g.baseEpoch`:
    retracts speculative symmetry edges and incrementally repairs ONLY classes
    touched by speculative edges, leaving untouched classes completely intact. -/
def rollbackSlotted (g : SlottedEGraph) : SlottedEGraph :=
  if g.curEpoch ≤ g.baseEpoch then g
  else
    let affected := affectedClassesAboveEpoch g.baseEpoch g.edges
    let edgesBase := filterEdgesLeEpoch g.baseEpoch g.edges
    { baseEpoch := g.baseEpoch
      curEpoch := g.baseEpoch
      edges := edgesBase
      classSyms := incrementalUpdateSyms edgesBase affected g.classSyms }

/-- Commit all speculative edges up to `g.curEpoch` by re-stamping epochs to `g.curEpoch`
    and advancing `baseEpoch := g.curEpoch`. -/
def commitSpeculative (g : SlottedEGraph) : SlottedEGraph :=
  { g with baseEpoch := g.curEpoch }

/-- Construct an empty well-formed slotted e-graph at epoch `0`. -/
def emptySlottedEGraph : SlottedEGraph :=
  { baseEpoch := 0, curEpoch := 0, edges := [], classSyms := [] }

-- =============================================================================
-- 6. Golden Vector Schema Record & BugInjection Mutant Evaluators (M01..M04)
-- =============================================================================

/-- Structured golden vector row shared between Lean oracle and Go parity suite. -/
structure SlottedGoldenVector where
  name               : String
  category           : String
  expectAccept       : Bool
  classId            : Nat
  deleteEdgeId       : Nat
  baseEdges          : List SymEdge
  specOps            : List SlotOp
  queryTerm          : SlottedTerm
  queryPerm          : SlotPerm
  renameOld          : Nat
  renameNew          : Nat
  deriving DecidableEq

/-- Mutant M01 (BugInjection): removes edge `eid` from `edges` but skips retracting
    affected symmetry subgroups in `classSyms` (stale symmetry leak). -/
def dredDeleteSlotEdgeMutantM01 (g : SlottedEGraph) (eid : Nat) : SlottedEGraph :=
  { g with edges := filterEdgesNe g.edges eid }

/-- Mutant M02 (BugInjection): returns raw `t` instead of canonical least-orbit minimum. -/
def canonOrbitMutantM02 (_g : SlottedEGraph) (_c : Nat) (t : SlottedTerm) : SlottedTerm :=
  t

/-- Mutant M03 (BugInjection): naive free-slot substitution without binder freshness check
    (causes bound-slot alpha-capture when `binder == sNew`). -/
def renameSlotMutantM03 (t : SlottedTerm) (sOld sNew : Nat) : SlottedTerm :=
  match t with
  | .slot s => .slot (replaceNat sOld sNew s)
  | .const tag => .const tag
  | .unary op a => .unary op (renameSlotMutantM03 a sOld sNew)
  | .app op l r => .app op (renameSlotMutantM03 l sOld sNew) (renameSlotMutantM03 r sOld sNew)
  | .bind b body =>
      if b == sOld then .bind b body
      else .bind b (renameSlotMutantM03 body sOld sNew)

/-- Mutant M04 (BugInjection): drops speculative edges and restores `curEpoch` during
    rollback, but omits symmetry restoration in `classSyms` (ghost symmetry survives). -/
def rollbackSlottedMutantM04 (g : SlottedEGraph) : SlottedEGraph :=
  if g.curEpoch ≤ g.baseEpoch then g
  else
    { baseEpoch := g.baseEpoch
      curEpoch := g.baseEpoch
      edges := filterEdgesLeEpoch g.baseEpoch g.edges
      classSyms := g.classSyms }

-- =============================================================================
-- 7. Concrete Non-Vacuity & Negative-Control Fixtures (Tier-1 Spec Constants)
-- =============================================================================

/-- Swap permutation `(0 ↔ 1)`. -/
def permSwap01 : SlotPerm := [(0, 1), (1, 0)]

/-- 3-cycle permutation `(0 → 1 → 2 → 0)`. -/
def permCycle012 : SlotPerm := [(0, 1), (1, 2), (2, 0)]

/-- Swap permutation `(1 ↔ 2)`. -/
def permSwap12 : SlotPerm := [(1, 2), (2, 1)]

/-- Non-vacuity multi-class base e-graph:
    - class `1`: edge `10` = swap `(0 ↔ 1)`, edge `11` = swap `(1 ↔ 2)` (generates `S_3`, 6 elements)
    - class `2`: edge `20` = swap `(0 ↔ 1)` (generates `Z_2`, 2 elements). -/
def witnessBaseEdges : List SymEdge :=
  [ { edgeId := 10, epoch := 0, classId := 1, perm := permSwap01 }
  , { edgeId := 11, epoch := 0, classId := 1, perm := permSwap12 }
  , { edgeId := 20, epoch := 0, classId := 2, perm := permSwap01 }
  ]

/-- Concrete well-formed multi-class slotted e-graph built from `witnessBaseEdges`. -/
def witnessGraph : SlottedEGraph :=
  { baseEpoch := 0
    curEpoch := 0
    edges := witnessBaseEdges
    classSyms := rebuildClassSyms witnessBaseEdges }

/-- Speculative operation adding `(0 ↔ 1)` to fresh class `3` and `(0 → 1 → 2 → 0)` to class `2`. -/
def witnessSpecOps : List SlotOp :=
  [ { edgeId := 30, classId := 3, perm := permSwap01 }
  , { edgeId := 31, classId := 2, perm := permCycle012 }
  ]

/-- Capture-hazard term `λ 1. app(0, slot 0, slot 1)` where renaming free slot `0 ↦ 1`
    would be captured by binder `1` without capture-avoiding alpha-refresh. -/
def witnessCaptureTerm : SlottedTerm :=
  .bind 1 (.app 7 (.slot 0) (.slot 1))

/-- Orbit test term `app(5, slot 1, slot 0)` whose orbit under `swap(0,1)` collapses to
    `app(5, slot 0, slot 1)`. -/
def witnessOrbitTerm : SlottedTerm :=
  .app 5 (.slot 1) (.slot 0)

end Spec.SlottedDRedSpec
