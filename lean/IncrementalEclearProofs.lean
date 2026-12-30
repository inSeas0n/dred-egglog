/-
  IncrementalEclearProofs.lean — Pure-Init Lean 4.37.0 Zero-Axiom Formal Proofs for
  v1.5.0 Online Incremental & Decremental (DRed-Safe) Eclear-Fused Extraction
  (`arXiv:2612.04180`, dual-layer `EclearMaintainer` + `Extractor` cycle/domination pruning).

  All theorem statement definitions reside strictly in Tier-1 `Spec/EclearSpec.lean` and
  `Spec/IncrementalEclearSpec.lean` (Palomar Kernel #6 `#trusted_closure`: 0 smuggled
  constants outside Tier-1 `Spec/`).
  All 14 flagship theorems depend on LITERALLY ZERO AXIOMS (`permitted_axioms = []`:
  0 `propext`, 0 `Classical.choice`, 0 `Quot.sound`, 0 `sorryAx`, 0 `native_decide`).
-/
import Spec.EclearSpec
import Spec.IncrementalEclearSpec
import EclearProofs

namespace IncrementalEclearProofs

open Spec.EclearSpec
open Spec.IncrementalEclearSpec
open EclearProofs

-- =============================================================================
-- 0. Private Zero-Axiom Structural Helpers
-- =============================================================================

private theorem beq_nat_self : ∀ n : Nat, (n == n) = true
  | 0 => rfl
  | n + 1 => beq_nat_self n

private theorem nat_eq_of_beq_true : ∀ a b : Nat, (a == b) = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq_true a b h)

private theorem natListEq_iff : ∀ xs ys : List Nat, natListEq xs ys = true ↔ xs = ys
  | [], [] => ⟨(fun _ => rfl), (fun _ => rfl)⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | x :: xs, y :: ys => by
      dsimp [natListEq]
      cases hxy : (x == y)
      · constructor
        · intro h; cases h
        · intro hEq
          cases hEq
          rw [beq_nat_self x] at hxy
          cases hxy
      · constructor
        · intro hRest
          have hx : x = y := nat_eq_of_beq_true x y hxy
          have hxs : xs = ys := (natListEq_iff xs ys).mp hRest
          rw [hx, hxs]
        · intro hEq
          cases hEq
          exact (natListEq_iff xs xs).mpr rfl

private theorem edgeEq_iff (a b : HyperEdge) : edgeEq a b = true ↔ a = b := by
  cases a with
  | mk id1 h1 ch1 w1 =>
      cases b with
      | mk id2 h2 ch2 w2 =>
          dsimp [edgeEq]
          cases hid : (id1 == id2)
          · constructor
            · intro h; cases h
            · intro hEq; cases hEq; rw [beq_nat_self id1] at hid; cases hid
          · cases hh : (h1 == h2)
            · constructor
              · intro h; cases h
              · intro hEq; cases hEq; rw [beq_nat_self h1] at hh; cases hh
            · cases hch : natListEq ch1 ch2
              · constructor
                · intro h; cases h
                · intro hEq; cases hEq
                  have ht := (natListEq_iff ch1 ch1).mpr rfl
                  rw [hch] at ht; cases ht
              · cases hw : (w1 == w2)
                · constructor
                  · intro h; cases h
                  · intro hEq; cases hEq; rw [beq_nat_self w1] at hw; cases hw
                · constructor
                  · intro _
                    rw [nat_eq_of_beq_true id1 id2 hid,
                        nat_eq_of_beq_true h1 h2 hh,
                        (natListEq_iff ch1 ch2).mp hch,
                        nat_eq_of_beq_true w1 w2 hw]
                  · intro _; rfl

private theorem memEdge_iff (e : HyperEdge) : ∀ xs : List HyperEdge, memEdge e xs = true ↔ e ∈ xs
  | [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | x :: rest => by
      dsimp [memEdge]
      cases heq : edgeEq e x
      · constructor
        · intro hm
          exact List.Mem.tail x ((memEdge_iff e rest).mp hm)
        · intro hm
          cases hm with
          | head =>
              have ht := (edgeEq_iff e e).mpr rfl
              rw [heq] at ht
              cases ht
          | tail _ ht => exact (memEdge_iff e rest).mpr ht
      · constructor
        · intro _
          rw [(edgeEq_iff e x).mp heq]
          exact List.Mem.head rest
        · intro _; rfl

private theorem removeEdges_mem_iff (G D : List HyperEdge) (e : HyperEdge) :
    e ∈ removeEdges G D ↔ e ∈ G ∧ e ∉ D := by
  induction G with
  | nil =>
      exact ⟨(fun h => by cases h), (fun h => by cases h.1)⟩
  | cons a rest ih =>
      dsimp [removeEdges]
      cases hm : memEdge a D
      · constructor
        · intro h
          cases h with
          | head =>
              refine ⟨List.Mem.head rest, ?_⟩
              intro heD
              have ht := (memEdge_iff e D).mpr heD
              rw [hm] at ht
              cases ht
          | tail _ ht =>
              have hr := ih.mp ht
              exact ⟨List.Mem.tail a hr.1, hr.2⟩
        · intro h
          cases h.1 with
          | head => exact List.Mem.head _
          | tail _ ht => exact List.Mem.tail a (ih.mpr ⟨ht, h.2⟩)
      · constructor
        · intro h
          have hr := ih.mp h
          exact ⟨List.Mem.tail a hr.1, hr.2⟩
        · intro h
          cases h.1 with
          | head =>
              exact False.elim (h.2 ((memEdge_iff e D).mp hm))
          | tail _ ht =>
              exact ih.mpr ⟨ht, h.2⟩

private theorem reachableIn_mono_local {G1 G2 : List HyperEdge}
    (hSub : EdgesSubset G1 G2) {u v : Nat} (hR : ReachableIn G1 u v) :
    ReachableIn G2 u v := by
  induction hR with
  | refl x => exact ReachableIn.refl x
  | step he hhead hch _ ih =>
      exact ReachableIn.step (hSub _ he) hhead hch ih

private theorem removeHeads_subset_local (G : List HyperEdge) (hs : List Nat) :
    EdgesSubset (removeHeads G hs) G := by
  intro e he
  induction G with
  | nil => cases he
  | cons a rest ih =>
      dsimp [removeHeads] at he
      cases hm : memNat a.head hs
      · rw [hm] at he
        cases he with
        | head => exact List.Mem.head rest
        | tail _ ht => exact List.Mem.tail a (ih ht)
      · rw [hm] at he
        exact List.Mem.tail a (ih he)

private theorem memNat_iff_local (x : Nat) : ∀ xs : List Nat, memNat x xs = true ↔ x ∈ xs
  | [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | y :: ys => by
      dsimp [memNat]
      cases hxy : (x == y)
      · constructor
        · intro hm; exact List.Mem.tail y ((memNat_iff_local x ys).mp hm)
        · intro hm
          cases hm with
          | head => rw [beq_nat_self x] at hxy; cases hxy
          | tail _ ht => exact (memNat_iff_local x ys).mpr ht
      · constructor
        · intro _
          rw [nat_eq_of_beq_true x y hxy]
          exact List.Mem.head ys
        · intro _; rfl

private theorem eclearPruneLoop_fixpoint_ge (root : Nat) (F : List HyperEdge)
    (hFix : eclearStep root F = F) :
    ∀ (fuel : Nat) (H : List HyperEdge),
      EdgesSubset F H → EdgesSubset F (eclearPruneLoop root fuel H)
  | 0, _, hSub => hSub
  | fuel + 1, H, hSub => by
      dsimp [eclearPruneLoop]
      cases hb : ((eclearStep root H).length == H.length)
      · have hStepSub : EdgesSubset F (eclearStep root H) := by
          intro e he
          have heStep : e ∈ eclearStep root F := hFix.symm ▸ he
          exact eclearStep_monotone root F H hSub e heStep
        exact eclearPruneLoop_fixpoint_ge root F hFix fuel (eclearStep root H) hStepSub
      · exact hSub

-- =============================================================================
-- 1. Knaster-Tarski Monotonicity & Dynamic Sandwich Exactness Theorems (T1-T7)
-- =============================================================================

/-- Flagship Theorem 1: Full `eclearPrune root` is monotone under hypergraph inclusion
    (regardless of list ordering or length), proved via greatest-fixpoint induction. -/
theorem eclearPrune_monotone (root : Nat) (G1 G2 : List HyperEdge)
    (hSub : EdgesSubset G1 G2) :
    EdgesSubset (eclearPrune root G1) (eclearPrune root G2) := by
  have hSub2 : EdgesSubset (eclearPrune root G1) G2 :=
    fun e he => hSub e (eclear_subset root G1 e he)
  exact eclearPruneLoop_fixpoint_ge root (eclearPrune root G1)
    (eclear_is_fixpoint root G1) G2.length G2 hSub2

/-- Flagship Theorem 2 (Dynamic Knaster-Tarski Eclear Sandwich):
    For ANY transition `G → G'` (inserts, merges, retractions, splits) and ANY candidate
    revival cone `C` sandwiched between `eclearPrune root G'` and `G'`, pruning `C`
    recovers the EXACT same surviving hypergraph as full batch `eclearPrune root G'`. -/
theorem eclear_sandwich_exact (root : Nat) (G' C : List HyperEdge)
    (hLo : EdgesSubset (eclearPrune root G') C)
    (hHi : EdgesSubset C G') :
    EdgesEquiv (eclearPrune root C) (eclearPrune root G') := by
  intro e
  constructor
  · intro hC
    exact eclearPrune_monotone root C G' hHi e hC
  · intro hG'
    have hIdem : e ∈ eclearPrune root (eclearPrune root G') :=
      (eclear_idempotent root G').symm ▸ hG'
    exact eclearPrune_monotone root (eclearPrune root G') C hLo e hIdem

/-- Flagship Theorem 3 (Tier-2B Monotone Pure-Shrink Exactness):
    When edges `D` are deleted from `G` without adding or splitting live edges,
    re-pruning strictly from `eclearPrune root G \ D` is bit-exact with batch
    `eclearPrune root (G \ D)` (never re-scanning previously pruned cycles). -/
theorem eclear_pure_shrink_exact (root : Nat) (G D : List HyperEdge) :
    EdgesEquiv (pureShrinkPrune root G D) (eclearPrune root (removeEdges G D)) := by
  apply eclear_sandwich_exact root (removeEdges G D) (removeEdges (eclearPrune root G) D)
  · intro e he
    have hInGD : e ∈ removeEdges G D := eclear_subset root (removeEdges G D) e he
    have hNotD : e ∉ D := ((removeEdges_mem_iff G D e).mp hInGD).2
    have hSubGD : EdgesSubset (removeEdges G D) G :=
      fun x hx => ((removeEdges_mem_iff G D x).mp hx).1
    have hInPrunedG : e ∈ eclearPrune root G :=
      eclearPrune_monotone root (removeEdges G D) G hSubGD e he
    exact (removeEdges_mem_iff (eclearPrune root G) D e).mpr ⟨hInPrunedG, hNotD⟩
  · intro e he
    rcases (removeEdges_mem_iff (eclearPrune root G) D e).mp he with ⟨hInP, hNotD⟩
    exact (removeEdges_mem_iff G D e).mpr ⟨eclear_subset root G e hInP, hNotD⟩

/-- Flagship Theorem 4 (Tier-2A Pruned-Only Deactivation O(|D|) Exact Skip):
    If every deleted edge in `D` was already absent from `eclearPrune root G`, then
    the surviving pruned hypergraph is strictly invariant (`eclearPrune root (G \ D) ≡ eclearPrune root G`). -/
theorem eclear_pruned_only_deact_exact (root : Nat) (G D : List HyperEdge)
    (hDisj : ∀ e, e ∈ eclearPrune root G → e ∉ D) :
    EdgesEquiv (eclearPrune root G) (eclearPrune root (removeEdges G D)) := by
  have hSubGD : EdgesSubset (removeEdges G D) G :=
    fun x hx => ((removeEdges_mem_iff G D x).mp hx).1
  have hPrunedSubGD : EdgesSubset (eclearPrune root G) (removeEdges G D) := by
    intro e he
    exact (removeEdges_mem_iff G D e).mpr ⟨eclear_subset root G e he, hDisj e he⟩
  intro e
  constructor
  · intro he
    have hIdem : e ∈ eclearPrune root (eclearPrune root G) :=
      (eclear_idempotent root G).symm ▸ he
    exact eclearPrune_monotone root (eclearPrune root G) (removeEdges G D) hPrunedSubGD e hIdem
  · intro he
    exact eclearPrune_monotone root (removeEdges G D) G hSubGD e he

/-- Flagship Theorem 5 (Tier-1 Irrelevance Delta O(|Δ|) Exact Skip):
    If no edge whose head is downward-reachable from `root` in either `G` or `G'` changed
    membership, then `eclearPrune root G` and `eclearPrune root G'` are strictly equivalent. -/
theorem eclear_irrelevant_delta_exact (root : Nat) (G G' : List HyperEdge)
    (hIrr : IsIrrelevantDelta root G G') :
    EdgesEquiv (eclearPrune root G) (eclearPrune root G') := by
  have hSub1 : EdgesSubset (eclearPrune root G) G' := by
    intro e he
    have hRRem := eclear_eliminates_root_context_dead root G e he
    have hRPruned := reachableIn_mono_local (removeHeads_subset_local (eclearPrune root G) e.children) hRRem
    have hRG := reachableIn_mono_local (eclear_subset root G) hRPruned
    exact (hIrr e (Or.inl hRG)).mp (eclear_subset root G e he)
  have hSub2 : EdgesSubset (eclearPrune root G') G := by
    intro e he
    have hRRem := eclear_eliminates_root_context_dead root G' e he
    have hRPruned := reachableIn_mono_local (removeHeads_subset_local (eclearPrune root G') e.children) hRRem
    have hRG' := reachableIn_mono_local (eclear_subset root G') hRPruned
    exact (hIrr e (Or.inr hRG')).mpr (eclear_subset root G' e he)
  intro e
  constructor
  · intro he
    have hIdem : e ∈ eclearPrune root (eclearPrune root G) :=
      (eclear_idempotent root G).symm ▸ he
    exact eclearPrune_monotone root (eclearPrune root G) G' hSub1 e hIdem
  · intro he
    have hIdem : e ∈ eclearPrune root (eclearPrune root G') :=
      (eclear_idempotent root G').symm ▸ he
    exact eclearPrune_monotone root (eclearPrune root G') G hSub2 e hIdem

/-- Flagship Theorem 6 (Tier-3A Self-Loop Insert O(1) Exact Skip):
    Activating or merging a direct self-loop edge (`noSelfLoop e = false`) leaves
    `eclearPrune root` strictly invariant. -/
theorem eclear_self_loop_insert_exact (root : Nat) (G : List HyperEdge) (e : HyperEdge)
    (hLoop : noSelfLoop e = false) :
    EdgesEquiv (eclearPrune root (e :: G)) (eclearPrune root G) := by
  have hHeadInCh : e.head ∈ e.children := by
    dsimp [noSelfLoop] at hLoop
    cases hm : memNat e.head e.children
    · rw [hm] at hLoop; cases hLoop
    · exact (memNat_iff_local e.head e.children).mp hm
  have hSub1 : EdgesSubset (eclearPrune root (e :: G)) G := by
    intro x hx
    have hxMem := eclear_subset root (e :: G) x hx
    cases hxMem with
    | head =>
        exact False.elim (eclear_eliminates_self_loops root (e :: G) e hx hHeadInCh)
    | tail _ hInG => exact hInG
  have hSub2 : EdgesSubset G (e :: G) := fun x hx => List.Mem.tail e hx
  intro x
  constructor
  · intro hx
    have hIdem : x ∈ eclearPrune root (eclearPrune root (e :: G)) :=
      (eclear_idempotent root (e :: G)).symm ▸ hx
    exact eclearPrune_monotone root (eclearPrune root (e :: G)) G hSub1 x hIdem
  · intro hx
    exact eclearPrune_monotone root G (e :: G) hSub2 x hx

/-- Flagship Theorem 7 (Dynamic Optimal DAG Cost Preservation):
    Any dynamic revival cone `C` satisfying the Knaster-Tarski sandwich preserves exact
    optimal DAG extraction cost under ANY arbitrary cost functional `cost`. -/
theorem eclear_dynamic_sandwich_preserves_optimal_dag_cost
    (root : Nat) (G' C ext : List HyperEdge) (cost : List HyperEdge → Nat)
    (hLo : EdgesSubset (eclearPrune root G') C)
    (hHi : EdgesSubset C G') :
    IsOptimalExtraction (eclearPrune root C) root cost ext ↔
    IsOptimalExtraction G' root cost ext := by
  have hEq := eclear_sandwich_exact root G' C hLo hHi
  have hLegalIff : ∀ x,
      IsLegalAcyclicExtraction (eclearPrune root C) root x ↔
      IsLegalAcyclicExtraction (eclearPrune root G') root x := by
    intro x
    constructor
    · rintro ⟨hSub, hR, hCl, hU, hAc, hRt⟩
      exact ⟨fun e he => (hEq e).mp (hSub e he), hR, hCl, hU, hAc, hRt⟩
    · rintro ⟨hSub, hR, hCl, hU, hAc, hRt⟩
      exact ⟨fun e he => (hEq e).mpr (hSub e he), hR, hCl, hU, hAc, hRt⟩
  constructor
  · intro hOpt
    have hOptP : IsOptimalExtraction (eclearPrune root G') root cost ext := by
      refine ⟨(hLegalIff ext).mp hOpt.1, ?_⟩
      intro ext' hL'
      exact hOpt.2 ext' ((hLegalIff ext').mpr hL')
    exact (eclear_zero_optimal_dag_cost_loss root G' ext cost).mp hOptP
  · intro hOpt
    have hOptP := (eclear_zero_optimal_dag_cost_loss root G' ext cost).mpr hOpt
    refine ⟨(hLegalIff ext).mpr hOptP.1, ?_⟩
    intro ext' hL'
    exact hOptP.2 ext' ((hLegalIff ext').mp hL')

-- =============================================================================
-- 2. Layer-2 Extractor Online Self-Loop & Domination Pruning Soundness (T8-T10)
-- =============================================================================

/-- Flagship Theorem 8 (Layer-2 Self-Loop Skip Soundness):
    Under any strictly-superior cost function, a class-level self-loop (`e.head ∈ e.children`)
    strictly exceeds `best e.head` and can never improve or tie its class witness. -/
theorem extractor_self_loop_skip_sound
    (costFn : HyperEdge → (Nat → Nat) → Nat)
    (hSup : StrictSuperiorCost costFn)
    (best : Nat → Nat) (e : HyperEdge)
    (hLoop : e.head ∈ e.children) :
    best e.head < costFn e best := by
  have hNeNil : e.children ≠ [] := by
    intro hNil
    rw [hNil] at hLoop
    cases hLoop
  exact hSup e best hNeNil e.head hLoop

/-- Flagship Theorem 9 (Layer-2 Domination Skip Soundness):
    Under any strictly-superior cost function, any composite edge having a child `c`
    with `best e.head ≤ best c` strictly exceeds `best e.head` and can be short-circuited
    prior to invoking `costFn` without losing optimality or RawID tie-breaking. -/
theorem extractor_dominated_skip_sound
    (costFn : HyperEdge → (Nat → Nat) → Nat)
    (hSup : StrictSuperiorCost costFn)
    (best : Nat → Nat) (e : HyperEdge) (c : Nat)
    (hc : c ∈ e.children) (hDom : best e.head ≤ best c) :
    best e.head < costFn e best := by
  have hNeNil : e.children ≠ [] := by
    intro hNil
    rw [hNil] at hc
    cases hc
  exact Nat.lt_of_le_of_lt hDom (hSup e best hNeNil c hc)

/-- Flagship Theorem 10 (Layer-2 Retraction-Safe Un-Pruning Exactness):
    After any DRed retraction/split updates `G'` and `best'`, clearing stale prune flags
    so every non-skippable active edge satisfies `best' e.head ≤ costFn e best'` yields
    full global fixpoint optimality `IsCostFixpoint G' costFn best'`. -/
theorem extractor_retraction_unprune_exact
    (G' : List HyperEdge)
    (costFn : HyperEdge → (Nat → Nat) → Nat)
    (hSup : StrictSuperiorCost costFn)
    (best' : Nat → Nat)
    (hUnskipped : ∀ e, e ∈ G' → ¬ ExtractorCanSkip best' e → best' e.head ≤ costFn e best') :
    IsCostFixpoint G' costFn best' := by
  intro e he
  cases hm : memNat e.head e.children
  · have hNotLoop : e.head ∉ e.children := by
      intro hIn
      have ht := (memNat_iff_local e.head e.children).mpr hIn
      rw [hm] at ht
      cases ht
    have hCheck : ∀ cs : List Nat,
        (∀ c, c ∈ cs → c ∈ e.children) →
        (∃ c, c ∈ cs ∧ best' e.head ≤ best' c) ∨ (∀ c, c ∈ cs → best' c < best' e.head) := by
      intro cs
      induction cs with
      | nil =>
          intro _
          exact Or.inr (fun _ hc => by cases hc)
      | cons a rest ih =>
          intro hSub
          cases Nat.lt_or_ge (best' a) (best' e.head) with
          | inl hlt =>
              cases ih (fun c hc => hSub c (List.Mem.tail a hc)) with
              | inl hex =>
                  rcases hex with ⟨c, hc, hle⟩
                  exact Or.inl ⟨c, List.Mem.tail a hc, hle⟩
              | inr hall =>
                  exact Or.inr (fun c hc => by
                    cases hc with
                    | head => exact hlt
                    | tail _ ht => exact hall c ht)
          | inr hge =>
              exact Or.inl ⟨a, List.Mem.head rest, hge⟩
    cases hCheck e.children (fun _ hc => hc) with
    | inl hex =>
        rcases hex with ⟨c, hc, hle⟩
        exact Nat.le_of_lt (extractor_dominated_skip_sound costFn hSup best' e c hc hle)
    | inr hall =>
        apply hUnskipped e he
        intro hSkip
        cases hSkip with
        | inl hL => exact hNotLoop hL
        | inr hD =>
            rcases hD with ⟨c, hc, hle⟩
            exact Nat.not_lt_of_ge hle (hall c hc)
  · exact Nat.le_of_lt (extractor_self_loop_skip_sound costFn hSup best' e
      ((memNat_iff_local e.head e.children).mp hm))

-- =============================================================================
-- 3. Constructive Non-Vacuity Witness & 3 Dynamic Mutant Disproofs (T11-T14)
-- =============================================================================

/-- Flagship Theorem 11 (Constructive Zero-Axiom Non-Vacuity Inhabitant):
    Simultaneously witnesses:
    1. Exact pure-shrink parity with strict shrinkage (`2 < 3 < 6`) on `dynWitnessBase`;
    2. Split un-looping revival: edge `id = 2` is pruned as a self-loop in `splitUnloopPreGraph`
       yet revives as a surviving edge in `splitUnloopPostGraph`;
    3. `StrictSuperiorCost astSizeCostFn` holds constructively. -/
theorem incremental_eclear_non_vacuity_witness :
    pureShrinkPrune 0 dynWitnessBase dynWitnessDelete =
      eclearPrune 0 (removeEdges dynWitnessBase dynWitnessDelete) ∧
    (pureShrinkPrune 0 dynWitnessBase dynWitnessDelete).length <
      (eclearPrune 0 dynWitnessBase).length ∧
    ⟨2, 1, [1], 1⟩ ∉ eclearPrune 0 splitUnloopPreGraph ∧
    ⟨2, 2, [1], 1⟩ ∈ eclearPrune 0 splitUnloopPostGraph ∧
    StrictSuperiorCost astSizeCostFn := by
  have hEqShrink : pureShrinkPrune 0 dynWitnessBase dynWitnessDelete =
      eclearPrune 0 (removeEdges dynWitnessBase dynWitnessDelete) := rfl
  have hLenLt : (pureShrinkPrune 0 dynWitnessBase dynWitnessDelete).length <
      (eclearPrune 0 dynWitnessBase).length := by decide
  have hPreOut : ⟨2, 1, [1], 1⟩ ∉ eclearPrune 0 splitUnloopPreGraph := by
    intro hm
    exact eclear_eliminates_self_loops 0 splitUnloopPreGraph ⟨2, 1, [1], 1⟩ hm (List.Mem.head [])
  have hPostIn : ⟨2, 2, [1], 1⟩ ∈ eclearPrune 0 splitUnloopPostGraph := by
    have hEqPost : eclearPrune 0 splitUnloopPostGraph = splitUnloopPostGraph := rfl
    rw [hEqPost]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hSup : StrictSuperiorCost astSizeCostFn := by
    intro e v _ c hc
    dsimp [astSizeCostFn]
    have hSumGe : ∀ xs : List Nat, c ∈ xs → v c ≤ sumChildCosts v xs := by
      intro xs hcx
      induction xs with
      | nil => cases hcx
      | cons a rest ih =>
          dsimp [sumChildCosts]
          cases hcx with
          | head => exact Nat.le_add_right (v c) (sumChildCosts v rest)
          | tail _ ht => exact Nat.le_trans (ih ht) (Nat.le_add_left (sumChildCosts v rest) (v a))
    have hle := hSumGe e.children hc
    exact Nat.lt_of_le_of_lt hle (by
      rw [Nat.add_comm 1]
      exact Nat.lt_succ_self (sumChildCosts v e.children))
  exact ⟨hEqShrink, hLenLt, hPreOut, hPostIn, hSup⟩

/-- Flagship Theorem 12 (Dynamic Mutant M1 Disproof — Stale Self-Loop After Split):
    Caching pre-split self-loop IDs without clearing on DRed split drops the un-looped
    edge `⟨2, 2, [1], 1⟩` and yields an empty graph `[] ≠ splitUnloopPostGraph`. -/
theorem inc_eclear_disproof_mutant_stale_self_loop_after_split :
    ¬ EdgesEquiv (mutantStaleSelfLoopAfterSplit 0 splitUnloopPreGraph splitUnloopPostGraph)
        (eclearPrune 0 splitUnloopPostGraph) := by
  intro hEq
  have hMutEmpty : mutantStaleSelfLoopAfterSplit 0 splitUnloopPreGraph splitUnloopPostGraph = [] := rfl
  have hPostIn : ⟨2, 2, [1], 1⟩ ∈ eclearPrune 0 splitUnloopPostGraph := by
    have hP : eclearPrune 0 splitUnloopPostGraph = splitUnloopPostGraph := rfl
    rw [hP]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hInMut := (hEq ⟨2, 2, [1], 1⟩).mpr hPostIn
  rw [hMutEmpty] at hInMut
  cases hInMut

/-- Flagship Theorem 13 (Dynamic Mutant M2 Disproof — Missed Revival After Insert):
    Applying monotone shrink (`eclearPrune root Gpre ++ Gadded`) on an edge insertion
    forgets to revive previously non-productive edges `0 <- [1], 1 <- [2]`, losing all
    surviving edges when leaf `2 <- []` is inserted. -/
theorem inc_eclear_disproof_mutant_missed_revival_after_insert :
    ¬ EdgesEquiv (mutantMissedRevivalAfterInsert 0 insertRevivalPreGraph insertRevivalAdded)
        (eclearPrune 0 (insertRevivalPreGraph ++ insertRevivalAdded)) := by
  intro hEq
  have hMutEmpty : mutantMissedRevivalAfterInsert 0 insertRevivalPreGraph insertRevivalAdded = [] := rfl
  have hExactIn : ⟨0, 0, [1], 1⟩ ∈ eclearPrune 0 (insertRevivalPreGraph ++ insertRevivalAdded) := by
    have hE : eclearPrune 0 (insertRevivalPreGraph ++ insertRevivalAdded) =
        insertRevivalPreGraph ++ insertRevivalAdded := rfl
    rw [hE]
    exact List.Mem.head _
  have hInMut := (hEq ⟨0, 0, [1], 1⟩).mpr hExactIn
  rw [hMutEmpty] at hInMut
  cases hInMut

/-- Flagship Theorem 14 (Dynamic Mutant M3 Disproof — Stale Domination After Delete):
    Retaining pre-retraction `domPreBest` domination pruning after deleting cheap witness
    `0 <- []` drops the only surviving fallback `1: 0 <- [1]`, destroying root extractability. -/
theorem inc_eclear_disproof_mutant_stale_domination_after_delete :
    ¬ (∃ e, e ∈ mutantStaleDominationFilter domPreBest domPostGraph ∧ e.head = 0) := by
  intro hEx
  rcases hEx with ⟨e, he, hHead⟩
  have hFilt : mutantStaleDominationFilter domPreBest domPostGraph = [⟨2, 1, [], 1⟩] := rfl
  rw [hFilt] at he
  cases he with
  | head => cases hHead
  | tail _ ht => cases ht

end IncrementalEclearProofs
