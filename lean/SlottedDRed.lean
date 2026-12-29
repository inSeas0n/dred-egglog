/-
  SlottedDRed.lean — Pure-Init Lean 4.37.0 Zero-Axiom Formal Proofs for
  Decremental Slotted α-Symmetry E-Graphs (`dred-egglog v1.4.0`).

  STRICT TIER SEPARATION (Palomar Kernel #6 `#trusted_closure`):
  This file contains PURE THEOREMS ONLY (zero `def`, `structure`, or `inductive`
  declarations). 100% of statement definitions live strictly in Tier-1
  `Spec/SlottedDRedSpec.lean`, certifying `0` smuggled constants under
  `--strict-spec-only` and `0` QED_LEAF Kernel #7 execution-boundary violations.

  AXIOM FOOTPRINT: LITERALLY ZERO AXIOMS (`permitted_axioms = []`: 0 `propext`,
  0 `Classical.choice`, 0 `Quot.sound`, 0 `sorryAx`, 0 `native_decide`, 0 Mathlib).
-/
import Spec.SlottedDRedSpec

namespace SlottedDRed

open Spec.SlottedDRedSpec

-- =============================================================================
-- 0. Private Structural Arithmetic, Boolean & List Helpers (Zero Axioms)
-- =============================================================================

private theorem beq_nat_self : ∀ n : Nat, (n == n) = true
  | 0 => rfl
  | n + 1 => beq_nat_self n

private theorem nat_eq_of_beq_true : ∀ a b : Nat, (a == b) = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq_true a b h)

private theorem beq_nat_false_of_ne {a b : Nat} (hne : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact False.elim (hne (nat_eq_of_beq_true a b hb))

private theorem if_true_eq {α : Sort u} (a b : α) : (if true = true then a else b) = a := rfl

private theorem if_false_eq {α : Sort u} (a b : α) : (if false = true then a else b) = b := rfl

private theorem bool_ite_true {b : Bool} (h : b = true) {α : Sort u} (a c : α) :
    (if b then a else c) = a := by
  cases b with
  | false => cases h
  | true => rfl

private theorem bool_ite_false {b : Bool} (h : b = false) {α : Sort u} (a c : α) :
    (if b then a else c) = c := by
  cases b with
  | false => rfl
  | true => cases h

private theorem ite_pos {c : Prop} [hdec : Decidable c] {α : Sort u} {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases hdec with
  | isTrue _ => rfl
  | isFalse hnot => exact False.elim (hnot h)

private theorem ite_neg {c : Prop} [hdec : Decidable c] {α : Sort u} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases hdec with
  | isTrue ht => exact False.elim (h ht)
  | isFalse _ => rfl

private theorem memNat_iff (x : Nat) : ∀ xs : List Nat, memNat x xs = true ↔ x ∈ xs
  | [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | y :: ys => by
      dsimp [memNat]
      by_cases hxy : x = y
      · subst hxy
        rw [beq_nat_self x, if_true_eq]
        exact ⟨fun _ => List.Mem.head ys, fun _ => rfl⟩
      · rw [beq_nat_false_of_ne hxy, if_false_eq]
        constructor
        · intro hm
          exact List.Mem.tail y ((memNat_iff x ys).mp hm)
        · intro hm
          cases hm with
          | head => exact False.elim (hxy rfl)
          | tail _ ht => exact (memNat_iff x ys).mpr ht

private theorem memNat_false_iff (x : Nat) (xs : List Nat) : memNat x xs = false ↔ x ∉ xs := by
  constructor
  · intro hf hm
    have ht := (memNat_iff x xs).mpr hm
    rw [hf] at ht
    cases ht
  · intro hnot
    cases hb : memNat x xs
    · rfl
    · exact False.elim (hnot ((memNat_iff x xs).mp hb))

private theorem allMemNat_iff (xs ys : List Nat) :
    allMemNat xs ys = true ↔ ∀ x, x ∈ xs → x ∈ ys := by
  induction xs with
  | nil => exact ⟨(fun _ _ h => by cases h), (fun _ => rfl)⟩
  | cons a rest ih =>
      dsimp [allMemNat]
      cases hm : memNat a ys
      · rw [if_false_eq]
        constructor
        · intro h; cases h
        · intro hall
          have ha := (memNat_iff a ys).mpr (hall a (List.Mem.head rest))
          rw [hm] at ha
          cases ha
      · rw [if_true_eq]
        constructor
        · intro hr x hx
          cases hx with
          | head => exact (memNat_iff a ys).mp hm
          | tail _ ht => exact (ih.mp hr) x ht
        · intro hall
          exact ih.mpr (fun x hx => hall x (List.Mem.tail a hx))

private theorem noDupNatB_iff : ∀ xs : List Nat, noDupNatB xs = true ↔ NoDupNat xs
  | [] => ⟨fun _ => NoDupNat.nil, fun _ => rfl⟩
  | x :: xs => by
      dsimp [noDupNatB]
      cases hm : memNat x xs
      · constructor
        · intro hnd
          exact NoDupNat.cons ((memNat_false_iff x xs).mp hm) ((noDupNatB_iff xs).mp hnd)
        · intro hnd
          cases hnd with
          | cons _ hrest => exact (noDupNatB_iff xs).mpr hrest
      · constructor
        · intro h; cases h
        · intro hnd
          cases hnd with
          | cons hnot _ => exact False.elim (hnot ((memNat_iff x xs).mp hm))

private theorem mem_append_iff {α : Type u} (x : α) (xs ys : List α) :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => by cases h1) (fun h2 => h2)⟩
  | cons a rest ih =>
      constructor
      · intro h
        cases h with
        | head => exact Or.inl (List.Mem.head rest)
        | tail _ ht =>
            cases ih.mp ht with
            | inl h1 => exact Or.inl (List.Mem.tail a h1)
            | inr h2 => exact Or.inr h2
      · intro h
        cases h with
        | inl h1 =>
            cases h1 with
            | head => exact List.Mem.head (rest ++ ys)
            | tail _ ht => exact List.Mem.tail a (ih.mpr (Or.inl ht))
        | inr h2 => exact List.Mem.tail a (ih.mpr (Or.inr h2))

private theorem mem_map_iff {α β : Type u} (f : α → β) (y : β) (xs : List α) :
    y ∈ xs.map f ↔ ∃ x, x ∈ xs ∧ f x = y := by
  induction xs with
  | nil =>
      exact ⟨(fun h => by cases h), (fun ⟨_, hx, _⟩ => by cases hx)⟩
  | cons a rest ih =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨a, List.Mem.head rest, rfl⟩
        | tail _ ht =>
            let ⟨x, hx, heq⟩ := ih.mp ht
            exact ⟨x, List.Mem.tail a hx, heq⟩
      · intro ⟨x, hx, heq⟩
        cases hx with
        | head =>
            subst heq
            exact List.Mem.head (rest.map f)
        | tail _ ht =>
            exact List.Mem.tail (f a) (ih.mpr ⟨x, ht, heq⟩)

private theorem list_map_append {α β : Type u} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | a :: rest, ys => congrArg (List.cons (f a)) (list_map_append f rest ys)

private theorem mem_filterNeNat_iff (h x : Nat) :
    ∀ xs : List Nat, x ∈ filterNeNat h xs ↔ x ∈ xs ∧ x ≠ h
  | [] => ⟨(fun hm => by cases hm), (fun ⟨hm, _⟩ => by cases hm)⟩
  | c :: cs => by
      dsimp [filterNeNat]
      by_cases hch : c = h
      · subst hch
        rw [beq_nat_self c, if_true_eq]
        constructor
        · intro hm
          let ⟨h1, h2⟩ := (mem_filterNeNat_iff c x cs).mp hm
          exact ⟨List.Mem.tail c h1, h2⟩
        · intro ⟨hm, hne⟩
          cases hm with
          | head => exact False.elim (hne rfl)
          | tail _ ht => exact (mem_filterNeNat_iff c x cs).mpr ⟨ht, hne⟩
      · rw [beq_nat_false_of_ne hch, if_false_eq]
        constructor
        · intro hm
          cases hm with
          | head => exact ⟨List.Mem.head cs, hch⟩
          | tail _ ht =>
              let ⟨h1, h2⟩ := (mem_filterNeNat_iff h x cs).mp ht
              exact ⟨List.Mem.tail c h1, h2⟩
        · intro ⟨hm, hne⟩
          cases hm with
          | head => exact List.Mem.head (filterNeNat h cs)
          | tail _ ht => exact List.Mem.tail c ((mem_filterNeNat_iff h x cs).mpr ⟨ht, hne⟩)

-- Strict sortedness predicate via universal pairwise bound (pure theorem helper, no inductive!)
private theorem strict_sorted_head_lt_tail {x y : Nat} {xs : List Nat}
    (h1 : x < y) (h2 : ∀ z, z ∈ xs → y < z) : ∀ z, z ∈ y :: xs → x < z := by
  intro z hz
  cases hz with
  | head => exact h1
  | tail _ ht => exact Nat.lt_trans h1 (h2 z ht)

private theorem nat_lt_irrefl (n : Nat) : ¬ (n < n) := Nat.lt_irrefl n

private theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => Nat.lt_irrefl a (heq ▸ h)

private theorem nat_lt_or_eq_or_gt (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  by_cases hlt : a < b
  · exact Or.inl hlt
  · by_cases heq : a = b
    · exact Or.inr (Or.inl heq)
    · have hle : b ≤ a := Nat.le_of_not_lt hlt
      exact Or.inr (Or.inr (Nat.lt_of_le_of_ne hle (fun hba => heq hba.symm)))

-- Strictly ascending list predicate encoded without new inductives (pure Prop recursion via List)
private theorem insertSortedNat_mem (x z : Nat) :
    ∀ xs : List Nat, z ∈ insertSortedNat x xs ↔ z = x ∨ z ∈ xs
  | [] => by
      dsimp [insertSortedNat]
      constructor
      · intro h
        cases h with
        | head => exact Or.inl rfl
        | tail _ ht => cases ht
      · intro h
        cases h with
        | inl heq => subst heq; exact List.Mem.head []
        | inr hm => cases hm
  | y :: ys => by
      dsimp [insertSortedNat]
      by_cases hxy : x < y
      · rw [ite_pos hxy]
        constructor
        · intro h
          cases h with
          | head => exact Or.inl rfl
          | tail _ ht => exact Or.inr ht
        · intro h
          cases h with
          | inl heq => subst heq; exact List.Mem.head (y :: ys)
          | inr hm => exact List.Mem.tail x hm
      · rw [ite_neg hxy]
        by_cases heq : x = y
        · subst heq
          rw [beq_nat_self x, if_true_eq]
          constructor
          · intro h; exact Or.inr h
          · intro h
            cases h with
            | inl hzx => subst hzx; exact List.Mem.head ys
            | inr hm => exact hm
        · rw [beq_nat_false_of_ne heq, if_false_eq]
          constructor
          · intro h
            cases h with
            | head => exact Or.inr (List.Mem.head ys)
            | tail _ ht =>
                cases (insertSortedNat_mem x z ys).mp ht with
                | inl hzx => exact Or.inl hzx
                | inr hzy => exact Or.inr (List.Mem.tail y hzy)
          · intro h
            cases h with
            | inl hzx =>
                exact List.Mem.tail y ((insertSortedNat_mem x z ys).mpr (Or.inl hzx))
            | inr hm =>
                cases hm with
                | head => exact List.Mem.head (insertSortedNat x ys)
                | tail _ ht =>
                    exact List.Mem.tail y ((insertSortedNat_mem x z ys).mpr (Or.inr ht))

private theorem sortUniqueNat_mem (z : Nat) :
    ∀ xs : List Nat, z ∈ sortUniqueNat xs ↔ z ∈ xs
  | [] => ⟨fun h => h, fun h => h⟩
  | x :: xs => by
      dsimp [sortUniqueNat]
      constructor
      · intro h
        cases (insertSortedNat_mem x z (sortUniqueNat xs)).mp h with
        | inl hzx => subst hzx; exact List.Mem.head xs
        | inr hrest => exact List.Mem.tail x ((sortUniqueNat_mem z xs).mp hrest)
      · intro h
        cases h with
        | head => exact (insertSortedNat_mem z z (sortUniqueNat xs)).mpr (Or.inl rfl)
        | tail _ ht =>
            exact (insertSortedNat_mem x z (sortUniqueNat xs)).mpr
              (Or.inr ((sortUniqueNat_mem z xs).mpr ht))

-- Direct boolean strict-ascending predicate on `List Nat` (using only Init types!)
private theorem sorted_lt_eq_of_mem_iff :
    ∀ (l1 l2 : List Nat),
      (∀ x xs, l1 = x :: xs → ∀ z, z ∈ xs → x < z) →
      (∀ (p : List Nat) (x : Nat) (xs : List Nat), l1 = p ++ x :: xs → ∀ z, z ∈ xs → x < z) →
      (∀ (p : List Nat) (x : Nat) (xs : List Nat), l2 = p ++ x :: xs → ∀ z, z ∈ xs → x < z) →
      (∀ z, z ∈ l1 ↔ z ∈ l2) →
      l1 = l2
  | [], [], _, _, _, _ => rfl
  | [], y :: ys, _, _, _, hmem => by
      have hy : y ∈ ([] : List Nat) := (hmem y).mpr (List.Mem.head ys)
      cases hy
  | x :: xs, [], _, _, _, hmem => by
      have hx : x ∈ ([] : List Nat) := (hmem x).mp (List.Mem.head xs)
      cases hx
  | x :: xs, y :: ys, _, h1, h2, hmem => by
      have hxlt : ∀ z, z ∈ xs → x < z := h1 [] x xs rfl
      have hylt : ∀ z, z ∈ ys → y < z := h2 [] y ys rfl
      have hxy : x = y := by
        cases nat_lt_or_eq_or_gt x y with
        | inl hlt =>
            have hxin : x ∈ y :: ys := (hmem x).mp (List.Mem.head xs)
            cases hxin with
            | head => exact False.elim (Nat.lt_irrefl x hlt)
            | tail _ ht => exact False.elim (Nat.lt_irrefl x (Nat.lt_trans hlt (hylt x ht)))
        | inr hrest =>
            cases hrest with
            | inl heq => exact heq
            | inr hgt =>
                have hyin : y ∈ x :: xs := (hmem y).mpr (List.Mem.head ys)
                cases hyin with
                | head => exact False.elim (Nat.lt_irrefl x hgt)
                | tail _ ht => exact False.elim (Nat.lt_irrefl y (Nat.lt_trans hgt (hxlt y ht)))
      subst hxy
      have h1' : ∀ (p : List Nat) (a : Nat) (as : List Nat), xs = p ++ a :: as → ∀ z, z ∈ as → a < z := by
        intro p a as hxs
        exact h1 (x :: p) a as (congrArg (List.cons x) hxs)
      have h2' : ∀ (p : List Nat) (a : Nat) (as : List Nat), ys = p ++ a :: as → ∀ z, z ∈ as → a < z := by
        intro p a as hys
        exact h2 (x :: p) a as (congrArg (List.cons x) hys)
      have hmem' : ∀ z, z ∈ xs ↔ z ∈ ys := by
        intro z
        constructor
        · intro hz
          have hne : z ≠ x := fun hzx => Nat.lt_irrefl x (hzx ▸ hxlt z hz)
          have hzin : z ∈ x :: ys := (hmem z).mp (List.Mem.tail x hz)
          cases hzin with
          | head => exact False.elim (hne rfl)
          | tail _ ht => exact ht
        · intro hz
          have hne : z ≠ x := fun hzx => Nat.lt_irrefl x (hzx ▸ hylt z hz)
          have hzin : z ∈ x :: xs := (hmem z).mpr (List.Mem.tail x hz)
          cases hzin with
          | head => exact False.elim (hne rfl)
          | tail _ ht => exact ht
      have hhd : ∀ a as, xs = a :: as → ∀ z, z ∈ as → a < z := fun a as hxs => h1' [] a as hxs
      exact congrArg (List.cons x) (sorted_lt_eq_of_mem_iff xs ys hhd h1' h2' hmem')

private theorem insertSortedNat_ordered (x : Nat) :
    ∀ xs : List Nat,
      (∀ (p : List Nat) (a : Nat) (as : List Nat), xs = p ++ a :: as → ∀ z, z ∈ as → a < z) →
      (∀ (p : List Nat) (a : Nat) (as : List Nat), insertSortedNat x xs = p ++ a :: as → ∀ z, z ∈ as → a < z)
  | [], _ => by
      intro p a as h z hz
      dsimp [insertSortedNat] at h
      cases p with
      | nil =>
          injection h with _ has
          subst has
          cases hz
      | cons p0 ps =>
          injection h with _ htail
          cases ps with
          | nil => cases htail
          | cons _ _ => cases htail
  | y :: ys, hord => by
      dsimp [insertSortedNat]
      by_cases hxy : x < y
      · rw [ite_pos hxy]
        intro p a as h z hz
        cases p with
        | nil =>
            injection h with ha has
            subst ha; subst has
            cases hz with
            | head => exact hxy
            | tail _ ht => exact Nat.lt_trans hxy (hord [] y ys rfl z ht)
        | cons p0 ps =>
            injection h with _ htail
            exact hord ps a as htail z hz
      · rw [ite_neg hxy]
        by_cases heq : x = y
        · subst heq
          rw [beq_nat_self x, if_true_eq]
          exact hord
        · rw [beq_nat_false_of_ne heq, if_false_eq]
          have hyx : y < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hxy) (fun h => heq h.symm)
          have hord_ys : ∀ (p : List Nat) (a : Nat) (as : List Nat), ys = p ++ a :: as → ∀ z, z ∈ as → a < z :=
            fun p a as hys => hord (y :: p) a as (congrArg (List.cons y) hys)
          have ih := insertSortedNat_ordered x ys hord_ys
          intro p a as h z hz
          cases p with
          | nil =>
              injection h with ha has
              subst ha; subst has
              cases (insertSortedNat_mem x z ys).mp hz with
              | inl hzx => subst hzx; exact hyx
              | inr hzy => exact hord [] y ys rfl z hzy
          | cons p0 ps =>
              injection h with _ htail
              exact ih ps a as htail z hz

private theorem sortUniqueNat_ordered :
    ∀ xs : List Nat,
      ∀ (p : List Nat) (a : Nat) (as : List Nat), sortUniqueNat xs = p ++ a :: as → ∀ z, z ∈ as → a < z
  | [] => by
      intro p a as h
      cases p with
      | nil => cases h
      | cons _ _ => cases h
  | x :: xs =>
      insertSortedNat_ordered x (sortUniqueNat xs) (sortUniqueNat_ordered xs)

private theorem sortUniqueNat_eq_of_mem_iff {l1 l2 : List Nat}
    (hmem : ∀ z, z ∈ l1 ↔ z ∈ l2) :
    sortUniqueNat l1 = sortUniqueNat l2 := by
  have h1 := sortUniqueNat_ordered l1
  have h2 := sortUniqueNat_ordered l2
  exact sorted_lt_eq_of_mem_iff (sortUniqueNat l1) (sortUniqueNat l2)
    (fun x xs hx => h1 [] x xs hx) h1 h2
    (fun z => ⟨fun hz => (sortUniqueNat_mem z l2).mpr ((hmem z).mp ((sortUniqueNat_mem z l1).mp hz)),
               fun hz => (sortUniqueNat_mem z l1).mpr ((hmem z).mpr ((sortUniqueNat_mem z l2).mp hz))⟩)

private theorem maxNat_ge_mem (x : Nat) : ∀ xs : List Nat, x ∈ xs → x ≤ maxNat xs
  | [], h => by cases h
  | a :: rest, h => by
      dsimp [maxNat]
      by_cases hlt : maxNat rest < a
      · rw [ite_pos hlt]
        cases h with
        | head => exact Nat.le_refl x
        | tail _ ht => exact Nat.le_trans (maxNat_ge_mem x rest ht) (Nat.le_of_lt hlt)
      · rw [ite_neg hlt]
        have hale : a ≤ maxNat rest := Nat.le_of_not_lt hlt
        cases h with
        | head => exact hale
        | tail _ ht => exact maxNat_ge_mem x rest ht

-- =============================================================================
-- 1. Finite Slot Permutation Group Algebra (Theorems 1..12)
-- =============================================================================

/-- Theorem 1: Identity permutation `[]` fixes every slot. -/
theorem applyPerm_id (s : Nat) : applyPerm [] s = s := rfl

private theorem applyPerm_not_mem_keys (s : Nat) :
    ∀ π : SlotPerm, s ∉ permKeys π → applyPerm π s = s
  | [], _ => rfl
  | (a, b) :: rest, hnot => by
      dsimp [applyPerm]
      have hsa : s ≠ a := fun h => hnot (h ▸ List.Mem.head (permKeys rest))
      rw [beq_nat_false_of_ne hsa, if_false_eq]
      exact applyPerm_not_mem_keys s rest (fun hm => hnot (List.Mem.tail a hm))

private theorem applyPerm_append (π₁ π₂ : SlotPerm) (s : Nat) :
    applyPerm (π₁ ++ π₂) s =
      if memNat s (permKeys π₁) then applyPerm π₁ s else applyPerm π₂ s := by
  induction π₁ with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | mk a b =>
          by_cases hsa : s = a
          · subst hsa
            have hm : memNat s (permKeys ((s, b) :: rest)) = true := by
              dsimp [permKeys, memNat]; rw [bool_ite_true (beq_nat_self s)]
            have hl : applyPerm (((s, b) :: rest) ++ π₂) s = b := by
              dsimp [applyPerm]; rw [bool_ite_true (beq_nat_self s)]
            have hr : applyPerm ((s, b) :: rest) s = b := by
              dsimp [applyPerm]; rw [bool_ite_true (beq_nat_self s)]
            rw [hl, bool_ite_true hm, hr]
          · have hbf : (s == a) = false := beq_nat_false_of_ne hsa
            have hm : memNat s (permKeys ((a, b) :: rest)) = memNat s (permKeys rest) := by
              dsimp [permKeys, memNat]; rw [bool_ite_false hbf]
            have hl : applyPerm (((a, b) :: rest) ++ π₂) s = applyPerm (rest ++ π₂) s := by
              dsimp [applyPerm]; rw [bool_ite_false hbf]
            have hr : applyPerm ((a, b) :: rest) s = applyPerm rest s := by
              dsimp [applyPerm]; rw [bool_ite_false hbf]
            rw [hl, hm, hr]
            exact ih

private theorem permKeys_mapComp (π₁ : SlotPerm) :
    ∀ π₂ : SlotPerm, permKeys (mapComp π₁ π₂) = permKeys π₂
  | [] => rfl
  | (a, _) :: rest => congrArg (List.cons a) (permKeys_mapComp π₁ rest)

private theorem applyPerm_mapComp (π₁ : SlotPerm) (s : Nat) :
    ∀ π₂ : SlotPerm, s ∈ permKeys π₂ →
      applyPerm (mapComp π₁ π₂) s = applyPerm π₁ (applyPerm π₂ s)
  | [], h => by cases h
  | (a, b) :: rest, h => by
      dsimp [mapComp, applyPerm]
      by_cases hsa : s = a
      · subst hsa
        rw [beq_nat_self s, if_true_eq, if_true_eq]
      · rw [beq_nat_false_of_ne hsa, if_false_eq, if_false_eq]
        cases h with
        | head => exact False.elim (hsa rfl)
        | tail _ ht => exact applyPerm_mapComp π₁ s rest ht

private theorem applyPerm_filterOutKeys (ks : List Nat) (s : Nat) (hnot : s ∉ ks) :
    ∀ π : SlotPerm, applyPerm (filterOutKeys ks π) s = applyPerm π s
  | [] => rfl
  | (a, b) :: rest => by
      dsimp [filterOutKeys]
      cases hm : memNat a ks
      · rw [if_false_eq]
        dsimp [applyPerm]
        by_cases hsa : s = a
        · subst hsa
          rw [beq_nat_self s, if_true_eq, if_true_eq]
        · rw [beq_nat_false_of_ne hsa, if_false_eq, if_false_eq]
          exact applyPerm_filterOutKeys ks s hnot rest
      · rw [if_true_eq]
        have hsa : s ≠ a := fun h => hnot (h ▸ (memNat_iff a ks).mp hm)
        dsimp [applyPerm]
        rw [beq_nat_false_of_ne hsa, if_false_eq]
        exact applyPerm_filterOutKeys ks s hnot rest

/-- Theorem 2: Unconditional composition law for finite-support slot permutations. -/
theorem applyPerm_permComp (π₁ π₂ : SlotPerm) (s : Nat) :
    applyPerm (permComp π₁ π₂) s = applyPerm π₁ (applyPerm π₂ s) := by
  dsimp [permComp]
  rw [applyPerm_append, permKeys_mapComp]
  cases hm : memNat s (permKeys π₂)
  · rw [if_false_eq]
    have hnot : s ∉ permKeys π₂ := (memNat_false_iff s (permKeys π₂)).mp hm
    rw [applyPerm_filterOutKeys (permKeys π₂) s hnot π₁, applyPerm_not_mem_keys s π₂ hnot]
  · rw [if_true_eq]
    exact applyPerm_mapComp π₁ s π₂ ((memNat_iff s (permKeys π₂)).mp hm)

/-- Theorem 3 (Headline): Associativity of slot permutation composition. -/
theorem permComp_assoc (π₁ π₂ π₃ : SlotPerm) (s : Nat) :
    applyPerm (permComp (permComp π₁ π₂) π₃) s = applyPerm (permComp π₁ (permComp π₂ π₃)) s := by
  rw [applyPerm_permComp, applyPerm_permComp, applyPerm_permComp, applyPerm_permComp]

/-- Theorem 4: Double inversion of a slot permutation is the exact identity. -/
theorem permInv_involutive : ∀ π : SlotPerm, permInv (permInv π) = π
  | [] => rfl
  | (a, b) :: rest => congrArg (List.cons (a, b)) (permInv_involutive rest)

/-- Theorem 5: The empty permutation `[]` is a bijection. -/
theorem isBijection_id : isBijection [] :=
  ⟨NoDupNat.nil, NoDupNat.nil, fun _ => ⟨fun h => h, fun h => h⟩⟩

private theorem permKeys_permInv : ∀ π : SlotPerm, permKeys (permInv π) = permVals π
  | [] => rfl
  | (_, b) :: rest => congrArg (List.cons b) (permKeys_permInv rest)

private theorem permVals_permInv : ∀ π : SlotPerm, permVals (permInv π) = permKeys π
  | [] => rfl
  | (a, _) :: rest => congrArg (List.cons a) (permVals_permInv rest)

/-- Theorem 6: Inversion preserves bijectivity. -/
theorem isBijection_permInv {π : SlotPerm} (hBij : isBijection π) : isBijection (permInv π) := by
  let ⟨hk, hv, hiff⟩ := hBij
  rw [isBijection, permKeys_permInv, permVals_permInv]
  exact ⟨hv, hk, fun s => ⟨(hiff s).mpr, (hiff s).mp⟩⟩

private theorem applyPerm_mem_of_nodup :
    ∀ (π : SlotPerm) (a b : Nat), NoDupNat (permKeys π) → (a, b) ∈ π → applyPerm π a = b
  | [], _, _, _, hm => by cases hm
  | (x, y) :: rest, a, b, hnd, hm => by
      cases hnd with
      | cons hnot hrest =>
          dsimp [applyPerm]
          cases hm with
          | head => rw [beq_nat_self x, if_true_eq]
          | tail _ ht =>
              have hmemk : a ∈ permKeys rest := by
                clear hnot hrest
                induction rest with
                | nil => cases ht
                | cons p ps ih =>
                    cases p with
                    | mk px py =>
                        cases ht with
                        | head => exact List.Mem.head (permKeys ps)
                        | tail _ ht2 => exact List.Mem.tail px (ih ht2)
              have hne : a ≠ x := fun h => hnot (h ▸ hmemk)
              rw [beq_nat_false_of_ne hne, if_false_eq]
              exact applyPerm_mem_of_nodup rest a b hrest ht

private theorem mem_pair_of_mem_keys :
    ∀ (π : SlotPerm) (s : Nat), NoDupNat (permKeys π) → s ∈ permKeys π → (s, applyPerm π s) ∈ π
  | [], _, _, h => by cases h
  | (a, b) :: rest, s, hnd, h => by
      cases hnd with
      | cons hnot hrest =>
          dsimp [applyPerm]
          cases h with
          | head =>
              rw [beq_nat_self a, if_true_eq]
              exact List.Mem.head rest
          | tail _ ht =>
              have hne : s ≠ a := fun hEq => hnot (hEq ▸ ht)
              rw [beq_nat_false_of_ne hne, if_false_eq]
              exact List.Mem.tail (a, b) (mem_pair_of_mem_keys rest s hrest ht)

private theorem mem_permInv_of_mem :
    ∀ (π : SlotPerm) (a b : Nat), (a, b) ∈ π → (b, a) ∈ permInv π
  | [], _, _, h => by cases h
  | (x, y) :: rest, a, b, h => by
      cases h with
      | head => exact List.Mem.head (permInv rest)
      | tail _ ht => exact List.Mem.tail (y, x) (mem_permInv_of_mem rest a b ht)

/-- Theorem 8 (Headline): Left inverse law for bijective slot permutations. -/
theorem permInv_left_inv {π : SlotPerm} (hBij : isBijection π) (s : Nat) :
    applyPerm (permInv π) (applyPerm π s) = s := by
  let ⟨hk, hv, hiff⟩ := hBij
  cases hm : memNat s (permKeys π)
  · have hnotk : s ∉ permKeys π := (memNat_false_iff s (permKeys π)).mp hm
    have hnotv : s ∉ permVals π := fun hv_in => hnotk ((hiff s).mpr hv_in)
    rw [applyPerm_not_mem_keys s π hnotk]
    apply applyPerm_not_mem_keys s (permInv π)
    rw [permKeys_permInv]
    exact hnotv
  · have hkin : s ∈ permKeys π := (memNat_iff s (permKeys π)).mp hm
    have hpair : (s, applyPerm π s) ∈ π := mem_pair_of_mem_keys π s hk hkin
    have hinvPair : (applyPerm π s, s) ∈ permInv π := mem_permInv_of_mem π s (applyPerm π s) hpair
    have hkInv : NoDupNat (permKeys (permInv π)) := by rw [permKeys_permInv]; exact hv
    exact applyPerm_mem_of_nodup (permInv π) (applyPerm π s) s hkInv hinvPair

/-- Theorem 9 (Headline): Right inverse law for bijective slot permutations. -/
theorem permInv_right_inv {π : SlotPerm} (hBij : isBijection π) (s : Nat) :
    applyPerm π (applyPerm (permInv π) s) = s := by
  have h := permInv_left_inv (isBijection_permInv hBij) s
  rw [permInv_involutive] at h
  exact h

private theorem applyPerm_inj {π : SlotPerm} (hBij : isBijection π) {a b : Nat}
    (heq : applyPerm π a = applyPerm π b) : a = b := by
  have h1 := congrArg (applyPerm (permInv π)) heq
  rw [permInv_left_inv hBij a, permInv_left_inv hBij b] at h1
  exact h1

private theorem permKeys_append (π₁ π₂ : SlotPerm) :
    permKeys (π₁ ++ π₂) = permKeys π₁ ++ permKeys π₂ := by
  induction π₁ with
  | nil => rfl
  | cons p rest ih => cases p; exact congrArg (List.cons _) ih

private theorem permVals_append (π₁ π₂ : SlotPerm) :
    permVals (π₁ ++ π₂) = permVals π₁ ++ permVals π₂ := by
  induction π₁ with
  | nil => rfl
  | cons p rest ih => cases p; exact congrArg (List.cons _) ih

private theorem mem_permKeys_filterOutKeys (ks : List Nat) (x : Nat) :
    ∀ π : SlotPerm, x ∈ permKeys (filterOutKeys ks π) ↔ x ∈ permKeys π ∧ x ∉ ks
  | [] => ⟨(fun h => by cases h), (fun ⟨h, _⟩ => by cases h)⟩
  | (a, b) :: rest => by
      dsimp [filterOutKeys]
      cases hm : memNat a ks
      · rw [if_false_eq]
        have hanot : a ∉ ks := (memNat_false_iff a ks).mp hm
        constructor
        · intro h
          cases h with
          | head => exact ⟨List.Mem.head (permKeys rest), hanot⟩
          | tail _ ht =>
              let ⟨h1, h2⟩ := (mem_permKeys_filterOutKeys ks x rest).mp ht
              exact ⟨List.Mem.tail a h1, h2⟩
        · intro ⟨h1, h2⟩
          cases h1 with
          | head => exact List.Mem.head _
          | tail _ ht => exact List.Mem.tail a ((mem_permKeys_filterOutKeys ks x rest).mpr ⟨ht, h2⟩)
      · rw [if_true_eq]
        have hain : a ∈ ks := (memNat_iff a ks).mp hm
        constructor
        · intro h
          let ⟨h1, h2⟩ := (mem_permKeys_filterOutKeys ks x rest).mp h
          exact ⟨List.Mem.tail a h1, h2⟩
        · intro ⟨h1, h2⟩
          cases h1 with
          | head => exact False.elim (h2 hain)
          | tail _ ht => exact (mem_permKeys_filterOutKeys ks x rest).mpr ⟨ht, h2⟩

private theorem noDupNat_filterOutKeys (ks : List Nat) :
    ∀ π : SlotPerm, NoDupNat (permKeys π) → NoDupNat (permKeys (filterOutKeys ks π))
  | [], _ => NoDupNat.nil
  | (a, b) :: rest, hnd => by
      cases hnd with
      | cons hnot hrest =>
          dsimp [filterOutKeys]
          cases memNat a ks
          · rw [if_false_eq]
            refine NoDupNat.cons ?_ (noDupNat_filterOutKeys ks rest hrest)
            intro hm
            exact hnot ((mem_permKeys_filterOutKeys ks a rest).mp hm).1
          · rw [if_true_eq]
            exact noDupNat_filterOutKeys ks rest hrest

private theorem noDupNat_append {xs ys : List Nat}
    (hx : NoDupNat xs) (hy : NoDupNat ys) (hdisj : ∀ z, z ∈ xs → z ∉ ys) :
    NoDupNat (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | cons hnot hrest ih =>
      refine NoDupNat.cons ?_ (ih (fun z hz => hdisj z (List.Mem.tail _ hz)))
      intro hm
      cases (mem_append_iff _ _ _).mp hm with
      | inl h1 => exact hnot h1
      | inr h2 => exact hdisj _ (List.Mem.head _) h2

private theorem permVals_eq_map_applyPerm :
    ∀ π : SlotPerm, NoDupNat (permKeys π) → permVals π = (permKeys π).map (applyPerm π)
  | [], _ => rfl
  | (a, b) :: rest, hnd => by
      cases hnd with
      | cons hnot hrest =>
          dsimp [permVals, permKeys, List.map, applyPerm]
          rw [beq_nat_self a, if_true_eq]
          apply congrArg (List.cons b)
          rw [permVals_eq_map_applyPerm rest hrest]
          have hmap : ∀ ks : List Nat, a ∉ ks →
              ks.map (applyPerm rest) = ks.map (fun s => if (s == a) = true then b else applyPerm rest s) := by
            intro ks hks
            induction ks with
            | nil => rfl
            | cons k krest ihk =>
                dsimp [List.map]
                have hne : k ≠ a := fun h => hks (h ▸ List.Mem.head krest)
                rw [beq_nat_false_of_ne hne, if_false_eq]
                exact congrArg (List.cons (applyPerm rest k)) (ihk (fun hm => hks (List.Mem.tail k hm)))
          exact hmap (permKeys rest) hnot

private theorem noDupNat_map_inj {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List Nat}, NoDupNat xs → NoDupNat (xs.map f)
  | [], _ => NoDupNat.nil
  | x :: rest, hnd => by
      cases hnd with
      | cons hnot hrest =>
          refine NoDupNat.cons ?_ (noDupNat_map_inj hinj hrest)
          intro hm
          let ⟨y, hy, hfy⟩ := (mem_map_iff f (f x) rest).mp hm
          have hxy : x = y := hinj x y hfy.symm
          exact hnot (hxy ▸ hy)

/-- Theorem 7: Composition of two bijective slot permutations is bijective. -/
theorem isBijection_permComp {π₁ π₂ : SlotPerm}
    (h1 : isBijection π₁) (h2 : isBijection π₂) : isBijection (permComp π₁ π₂) := by
  have hkComp : NoDupNat (permKeys (permComp π₁ π₂)) := by
    dsimp [permComp]
    rw [permKeys_append, permKeys_mapComp]
    refine noDupNat_append h2.1 (noDupNat_filterOutKeys (permKeys π₂) π₁ h1.1) ?_
    intro z hz hfilt
    exact ((mem_permKeys_filterOutKeys (permKeys π₂) z π₁).mp hfilt).2 hz
  have hkeysMem : ∀ s, s ∈ permKeys (permComp π₁ π₂) ↔ s ∈ permKeys π₂ ∨ s ∈ permKeys π₁ := by
    intro s
    dsimp [permComp]
    rw [permKeys_append, permKeys_mapComp]
    constructor
    · intro h
      cases (mem_append_iff s _ _).mp h with
      | inl h2k => exact Or.inl h2k
      | inr h1k => exact Or.inr ((mem_permKeys_filterOutKeys _ s π₁).mp h1k).1
    · intro h
      apply (mem_append_iff s _ _).mpr
      cases h with
      | inl h2k => exact Or.inl h2k
      | inr h1k =>
          cases hm : memNat s (permKeys π₂)
          · exact Or.inr ((mem_permKeys_filterOutKeys _ s π₁).mpr ⟨h1k, (memNat_false_iff s (permKeys π₂)).mp hm⟩)
          · exact Or.inl ((memNat_iff s (permKeys π₂)).mp hm)
  have hvalsEq : permVals (permComp π₁ π₂) = (permKeys (permComp π₁ π₂)).map (applyPerm (permComp π₁ π₂)) :=
    permVals_eq_map_applyPerm (permComp π₁ π₂) hkComp
  have hinjComp : ∀ a b, applyPerm (permComp π₁ π₂) a = applyPerm (permComp π₁ π₂) b → a = b := by
    intro a b hab
    rw [applyPerm_permComp, applyPerm_permComp] at hab
    exact applyPerm_inj h2 (applyPerm_inj h1 hab)
  have hvComp : NoDupNat (permVals (permComp π₁ π₂)) := by
    rw [hvalsEq]
    exact noDupNat_map_inj hinjComp hkComp
  have hclosed : ∀ π : SlotPerm, isBijection π → ∀ s, s ∈ permKeys π ↔ applyPerm π s ∈ permKeys π := by
    intro π hB s
    have hve := permVals_eq_map_applyPerm π hB.1
    constructor
    · intro hsk
      have hmemv : applyPerm π s ∈ permVals π := by
        rw [hve]
        exact (mem_map_iff (applyPerm π) (applyPerm π s) (permKeys π)).mpr ⟨s, hsk, rfl⟩
      exact (hB.2.2 (applyPerm π s)).mpr hmemv
    · intro happk
      have happv : applyPerm π s ∈ permVals π := (hB.2.2 (applyPerm π s)).mp happk
      rw [hve] at happv
      let ⟨x, hxk, hfx⟩ := (mem_map_iff (applyPerm π) (applyPerm π s) (permKeys π)).mp happv
      have hxs : x = s := applyPerm_inj hB hfx
      exact hxs ▸ hxk
  have himg : ∀ s, s ∈ permKeys (permComp π₁ π₂) ↔ s ∈ permVals (permComp π₁ π₂) := by
    intro s
    rw [hvalsEq]
    constructor
    · intro hsk
      apply (mem_map_iff (applyPerm (permComp π₁ π₂)) s _).mpr
      let u := applyPerm (permInv π₂) (applyPerm (permInv π₁) s)
      have huapp : applyPerm (permComp π₁ π₂) u = s := by
        rw [applyPerm_permComp]
        dsimp [u]
        rw [permInv_right_inv h2, permInv_right_inv h1]
      have huk : u ∈ permKeys (permComp π₁ π₂) := by
        cases hm2 : memNat u (permKeys π₂)
        · cases hm1 : memNat u (permKeys π₁)
          · have hu2 : applyPerm π₂ u = u := applyPerm_not_mem_keys u π₂ ((memNat_false_iff u _).mp hm2)
            have hu1 : applyPerm π₁ u = u := applyPerm_not_mem_keys u π₁ ((memNat_false_iff u _).mp hm1)
            have hus : u = s := by rw [← huapp, applyPerm_permComp, hu2, hu1]
            exact hus ▸ hsk
          · exact (hkeysMem u).mpr (Or.inr ((memNat_iff u _).mp hm1))
        · exact (hkeysMem u).mpr (Or.inl ((memNat_iff u _).mp hm2))
      exact ⟨u, huk, huapp⟩
    · intro hmemv
      let ⟨x, hxk, hfx⟩ := (mem_map_iff (applyPerm (permComp π₁ π₂)) s _).mp hmemv
      rw [← hfx, applyPerm_permComp]
      cases (hkeysMem x).mp hxk with
      | inl hx2 =>
          have hy2 : applyPerm π₂ x ∈ permKeys π₂ := (hclosed π₂ h2 x).mp hx2
          cases hm1 : memNat (applyPerm π₂ x) (permKeys π₁)
          · rw [applyPerm_not_mem_keys _ π₁ ((memNat_false_iff _ _).mp hm1)]
            exact (hkeysMem _).mpr (Or.inl hy2)
          · exact (hkeysMem _).mpr (Or.inr ((hclosed π₁ h1 _).mp ((memNat_iff _ _).mp hm1)))
      | inr hx1 =>
          cases hm2 : memNat x (permKeys π₂)
          · rw [applyPerm_not_mem_keys x π₂ ((memNat_false_iff x _).mp hm2)]
            exact (hkeysMem _).mpr (Or.inr ((hclosed π₁ h1 x).mp hx1))
          · have hy2 : applyPerm π₂ x ∈ permKeys π₂ := (hclosed π₂ h2 x).mp ((memNat_iff x _).mp hm2)
            cases hm1 : memNat (applyPerm π₂ x) (permKeys π₁)
            · rw [applyPerm_not_mem_keys _ π₁ ((memNat_false_iff _ _).mp hm1)]
              exact (hkeysMem _).mpr (Or.inl hy2)
            · exact (hkeysMem _).mpr (Or.inr ((hclosed π₁ h1 _).mp ((memNat_iff _ _).mp hm1)))
  exact ⟨hkComp, hvComp, himg⟩

/-- Theorem 10: Executable `isBijectionB` reflects propositional `isBijection` exactly. -/
theorem isBijectionB_iff (π : SlotPerm) : isBijectionB π = true ↔ isBijection π := by
  dsimp [isBijectionB, isBijection]
  cases h1 : noDupNatB (permKeys π)
  · exact ⟨(fun h => by cases h),
      (fun ⟨hk, _, _⟩ => by have e := (noDupNatB_iff _).mpr hk; rw [h1] at e; cases e)⟩
  · cases h2 : noDupNatB (permVals π)
    · exact ⟨(fun h => by cases h),
        (fun ⟨_, hv, _⟩ => by have e := (noDupNatB_iff _).mpr hv; rw [h2] at e; cases e)⟩
    · cases h3 : allMemNat (permKeys π) (permVals π)
      · exact ⟨(fun h => by cases h),
          (fun ⟨_, _, hiff⟩ => by have e := (allMemNat_iff _ _).mpr (fun s hs => (hiff s).mp hs); rw [h3] at e; cases e)⟩
      · cases h4 : allMemNat (permVals π) (permKeys π)
        · exact ⟨(fun h => by cases h),
            (fun ⟨_, _, hiff⟩ => by have e := (allMemNat_iff _ _).mpr (fun s hs => (hiff s).mpr hs); rw [h4] at e; cases e)⟩
        · exact ⟨(fun _ => ⟨(noDupNatB_iff _).mp h1, (noDupNatB_iff _).mp h2,
            fun s => ⟨(allMemNat_iff _ _).mp h3 s, (allMemNat_iff _ _).mp h4 s⟩⟩), (fun _ => rfl)⟩

private theorem mem_filterMoved_iff (π : SlotPerm) (s : Nat) :
    ∀ ks : List Nat, s ∈ filterMoved π ks ↔ s ∈ ks ∧ applyPerm π s ≠ s
  | [] => ⟨(fun h => by cases h), (fun ⟨h, _⟩ => by cases h)⟩
  | k :: rest => by
      dsimp [filterMoved]
      cases hb : (applyPerm π k == k)
      · rw [if_false_eq]
        have hne : applyPerm π k ≠ k := fun heq => by rw [heq, beq_nat_self] at hb; cases hb
        constructor
        · intro h
          cases h with
          | head => exact ⟨List.Mem.head rest, hne⟩
          | tail _ ht =>
              let ⟨h1, h2⟩ := (mem_filterMoved_iff π s rest).mp ht
              exact ⟨List.Mem.tail k h1, h2⟩
        · intro ⟨h1, h2⟩
          cases h1 with
          | head => exact List.Mem.head _
          | tail _ ht => exact List.Mem.tail k ((mem_filterMoved_iff π s rest).mpr ⟨ht, h2⟩)
      · rw [if_true_eq]
        have heq : applyPerm π k = k := nat_eq_of_beq_true _ _ hb
        constructor
        · intro h
          let ⟨h1, h2⟩ := (mem_filterMoved_iff π s rest).mp h
          exact ⟨List.Mem.tail k h1, h2⟩
        · intro ⟨h1, h2⟩
          cases h1 with
          | head => exact False.elim (h2 heq)
          | tail _ ht => exact (mem_filterMoved_iff π s rest).mpr ⟨ht, h2⟩

private theorem applyPerm_buildPermEntries (π : SlotPerm) (s : Nat) :
    ∀ ks : List Nat, applyPerm (buildPermEntries π ks) s =
      if memNat s ks then applyPerm π s else s
  | [] => rfl
  | k :: rest => by
      by_cases hsk : s = k
      · subst hsk
        have hm : memNat s (s :: rest) = true := by
          dsimp [memNat]; rw [bool_ite_true (beq_nat_self s)]
        have hl : applyPerm (buildPermEntries π (s :: rest)) s = applyPerm π s := by
          dsimp [buildPermEntries, applyPerm]; rw [bool_ite_true (beq_nat_self s)]
        rw [hl, bool_ite_true hm]
      · have hbf : (s == k) = false := beq_nat_false_of_ne hsk
        have hm : memNat s (k :: rest) = memNat s rest := by
          dsimp [memNat]; rw [bool_ite_false hbf]
        have hl : applyPerm (buildPermEntries π (k :: rest)) s = applyPerm (buildPermEntries π rest) s := by
          dsimp [buildPermEntries, applyPerm]; rw [bool_ite_false hbf]
        rw [hl, hm]
        exact applyPerm_buildPermEntries π s rest

/-- Theorem 11: Canonicalizing a slot permutation preserves its action on every slot. -/
theorem applyPerm_canonPerm (π : SlotPerm) (s : Nat) :
    applyPerm (canonPerm π) s = applyPerm π s := by
  dsimp [canonPerm]
  rw [applyPerm_buildPermEntries]
  cases hm : memNat s (filterMoved π (sortUniqueNat (permKeys π)))
  · rw [if_false_eq]
    have hnot := (memNat_false_iff s _).mp hm
    by_cases hfix : applyPerm π s = s
    · exact hfix.symm
    · have hkin : s ∈ permKeys π := by
        cases hmk : memNat s (permKeys π)
        · exact False.elim (hfix (applyPerm_not_mem_keys s π ((memNat_false_iff s _).mp hmk)))
        · exact (memNat_iff s _).mp hmk
      have hmin : s ∈ filterMoved π (sortUniqueNat (permKeys π)) :=
        (mem_filterMoved_iff π s _).mpr ⟨(sortUniqueNat_mem s _).mpr hkin, hfix⟩
      exact False.elim (hnot hmin)
  · rw [if_true_eq]

private theorem filterMoved_ordered (π : SlotPerm) :
    ∀ ks : List Nat,
      (∀ (p : List Nat) (a : Nat) (as : List Nat), ks = p ++ a :: as → ∀ z, z ∈ as → a < z) →
      (∀ (p : List Nat) (a : Nat) (as : List Nat), filterMoved π ks = p ++ a :: as → ∀ z, z ∈ as → a < z)
  | [], _ => by
      intro p a as h
      cases p with
      | nil => cases h
      | cons _ _ => cases h
  | k :: rest, hord => by
      have hrest : ∀ (p : List Nat) (a : Nat) (as : List Nat), rest = p ++ a :: as → ∀ z, z ∈ as → a < z :=
        fun p a as hr => hord (k :: p) a as (congrArg (List.cons k) hr)
      have ih := filterMoved_ordered π rest hrest
      dsimp [filterMoved]
      cases (applyPerm π k == k)
      · rw [if_false_eq]
        intro p a as h z hz
        cases p with
        | nil =>
            injection h with ha has
            subst ha; subst has
            exact hord [] k rest rfl z ((mem_filterMoved_iff π z rest).mp hz).1
        | cons p0 ps =>
            injection h with _ htail
            exact ih ps a as htail z hz
      · rw [if_true_eq]
        exact ih

private theorem buildPermEntries_congr {π₁ π₂ : SlotPerm} (heq : PermEquiv π₁ π₂) :
    ∀ ks : List Nat, buildPermEntries π₁ ks = buildPermEntries π₂ ks
  | [] => rfl
  | k :: rest => by
      dsimp [buildPermEntries]
      rw [heq k, buildPermEntries_congr heq rest]

/-- Theorem 12: Extensionally equivalent slot permutations have literally equal canonical forms. -/
theorem canonPerm_eq_of_permEquiv {π₁ π₂ : SlotPerm} (heq : PermEquiv π₁ π₂) :
    canonPerm π₁ = canonPerm π₂ := by
  dsimp [canonPerm]
  have h1 := filterMoved_ordered π₁ (sortUniqueNat (permKeys π₁)) (sortUniqueNat_ordered (permKeys π₁))
  have h2 := filterMoved_ordered π₂ (sortUniqueNat (permKeys π₂)) (sortUniqueNat_ordered (permKeys π₂))
  have hmem : ∀ z, z ∈ filterMoved π₁ (sortUniqueNat (permKeys π₁)) ↔
      z ∈ filterMoved π₂ (sortUniqueNat (permKeys π₂)) := by
    intro z
    constructor
    · intro hz1
      have hne1 : applyPerm π₁ z ≠ z := ((mem_filterMoved_iff π₁ z _).mp hz1).2
      have hne2 : applyPerm π₂ z ≠ z := fun h => hne1 ((heq z).trans h)
      have hkin2 : z ∈ permKeys π₂ := by
        cases hm : memNat z (permKeys π₂)
        · exact False.elim (hne2 (applyPerm_not_mem_keys z π₂ ((memNat_false_iff z _).mp hm)))
        · exact (memNat_iff z _).mp hm
      exact (mem_filterMoved_iff π₂ z _).mpr ⟨(sortUniqueNat_mem z _).mpr hkin2, hne2⟩
    · intro hz2
      have hne2 : applyPerm π₂ z ≠ z := ((mem_filterMoved_iff π₂ z _).mp hz2).2
      have hne1 : applyPerm π₁ z ≠ z := fun h => hne2 ((heq z).symm.trans h)
      have hkin1 : z ∈ permKeys π₁ := by
        cases hm : memNat z (permKeys π₁)
        · exact False.elim (hne1 (applyPerm_not_mem_keys z π₁ ((memNat_false_iff z _).mp hm)))
        · exact (memNat_iff z _).mp hm
      exact (mem_filterMoved_iff π₁ z _).mpr ⟨(sortUniqueNat_mem z _).mpr hkin1, hne1⟩
  have hlistEq := sorted_lt_eq_of_mem_iff _ _ (fun x xs hx => h1 [] x xs hx) h1 h2 hmem
  rw [hlistEq]
  exact buildPermEntries_congr heq _

private theorem isBijection_canonPerm {π : SlotPerm} (hBij : isBijection π) :
    isBijection (canonPerm π) := by
  have hord := filterMoved_ordered π (sortUniqueNat (permKeys π)) (sortUniqueNat_ordered (permKeys π))
  have hkeysOf : ∀ ks : List Nat, permKeys (buildPermEntries π ks) = ks := by
    intro ks; induction ks with
    | nil => rfl
    | cons k rest ih => exact congrArg (List.cons k) ih
  have hndOfOrd : ∀ ks : List Nat,
      (∀ (p : List Nat) (a : Nat) (as : List Nat), ks = p ++ a :: as → ∀ z, z ∈ as → a < z) →
      NoDupNat ks := by
    intro ks ho
    induction ks with
    | nil => exact NoDupNat.nil
    | cons k rest ih =>
        refine NoDupNat.cons ?_ (ih (fun p a as hr => ho (k :: p) a as (congrArg (List.cons k) hr)))
        intro hm
        exact Nat.lt_irrefl k (ho [] k rest rfl k hm)
  have hkCanon : NoDupNat (permKeys (canonPerm π)) := by
    dsimp [canonPerm]
    rw [hkeysOf]
    exact hndOfOrd _ hord
  have hvalsEq := permVals_eq_map_applyPerm (canonPerm π) hkCanon
  have hinj : ∀ a b, applyPerm (canonPerm π) a = applyPerm (canonPerm π) b → a = b := by
    intro a b hab
    rw [applyPerm_canonPerm, applyPerm_canonPerm] at hab
    exact applyPerm_inj hBij hab
  have hvCanon : NoDupNat (permVals (canonPerm π)) := by
    rw [hvalsEq]
    exact noDupNat_map_inj hinj hkCanon
  have hkeyIff : ∀ s, s ∈ permKeys (canonPerm π) ↔ applyPerm π s ≠ s := by
    intro s
    dsimp [canonPerm]
    rw [hkeysOf]
    constructor
    · intro h; exact ((mem_filterMoved_iff π s _).mp h).2
    · intro hne
      apply (mem_filterMoved_iff π s _).mpr
      cases hm : memNat s (permKeys π)
      · exact False.elim (hne (applyPerm_not_mem_keys s π ((memNat_false_iff s _).mp hm)))
      · exact ⟨(sortUniqueNat_mem s _).mpr ((memNat_iff s _).mp hm), hne⟩
  have himg : ∀ s, s ∈ permKeys (canonPerm π) ↔ s ∈ permVals (canonPerm π) := by
    intro s
    rw [hvalsEq]
    constructor
    · intro hsk
      apply (mem_map_iff (applyPerm (canonPerm π)) s _).mpr
      have hne : applyPerm π s ≠ s := (hkeyIff s).mp hsk
      let u := applyPerm (permInv π) s
      have huapp : applyPerm (canonPerm π) u = s := by
        rw [applyPerm_canonPerm]
        exact permInv_right_inv hBij s
      have hune : applyPerm π u ≠ u := by
        intro hfix
        rw [permInv_right_inv hBij s] at hfix
        have h1 := congrArg (applyPerm π) hfix
        rw [permInv_right_inv hBij s] at h1
        exact hne h1
      exact ⟨u, (hkeyIff u).mpr hune, huapp⟩
    · intro hmemv
      let ⟨x, hxk, hfx⟩ := (mem_map_iff (applyPerm (canonPerm π)) s _).mp hmemv
      have hxne : applyPerm π x ≠ x := (hkeyIff x).mp hxk
      rw [applyPerm_canonPerm] at hfx
      rw [← hfx]
      apply (hkeyIff (applyPerm π x)).mpr
      intro hfix
      exact hxne (applyPerm_inj hBij hfix)
  exact ⟨hkCanon, hvCanon, himg⟩

-- =============================================================================
-- 2. Slotted Term Equivariance & Capture-Avoiding Alpha-Renaming (Theorems 13..16)
-- =============================================================================

/-- Theorem 13: Identity permutation acts trivially on every slotted term. -/
theorem applyPermToTerm_id : ∀ t : SlottedTerm, applyPermToTerm [] t = t
  | .slot _ => rfl
  | .const _ => rfl
  | .unary op a => congrArg (SlottedTerm.unary op) (applyPermToTerm_id a)
  | .app op l r => by
      dsimp [applyPermToTerm]
      rw [applyPermToTerm_id l, applyPermToTerm_id r]
  | .bind b body => congrArg (SlottedTerm.bind b) (applyPermToTerm_id body)

/-- Theorem 14: Equivariant action respects slot permutation composition. -/
theorem applyPermToTerm_comp (π₁ π₂ : SlotPerm) :
    ∀ t : SlottedTerm,
      applyPermToTerm (permComp π₁ π₂) t = applyPermToTerm π₁ (applyPermToTerm π₂ t)
  | .slot s => congrArg SlottedTerm.slot (applyPerm_permComp π₁ π₂ s)
  | .const _ => rfl
  | .unary op a => congrArg (SlottedTerm.unary op) (applyPermToTerm_comp π₁ π₂ a)
  | .app op l r => by
      dsimp [applyPermToTerm]
      rw [applyPermToTerm_comp π₁ π₂ l, applyPermToTerm_comp π₁ π₂ r]
  | .bind b body => by
      dsimp [applyPermToTerm]
      rw [applyPerm_permComp π₁ π₂ b, applyPermToTerm_comp π₁ π₂ body]

/-- Theorem 15: Left-inverse equivariance on slotted terms for bijective permutations. -/
theorem applyPermToTerm_inv_left {π : SlotPerm} (hBij : isBijection π) :
    ∀ t : SlottedTerm, applyPermToTerm (permInv π) (applyPermToTerm π t) = t
  | .slot s => congrArg SlottedTerm.slot (permInv_left_inv hBij s)
  | .const _ => rfl
  | .unary op a => congrArg (SlottedTerm.unary op) (applyPermToTerm_inv_left hBij a)
  | .app op l r => by
      dsimp [applyPermToTerm]
      rw [applyPermToTerm_inv_left hBij l, applyPermToTerm_inv_left hBij r]
  | .bind b body => by
      dsimp [applyPermToTerm]
      rw [permInv_left_inv hBij b, applyPermToTerm_inv_left hBij body]

private theorem applyPermToTerm_congr {π₁ π₂ : SlotPerm} (heq : PermEquiv π₁ π₂) :
    ∀ t : SlottedTerm, applyPermToTerm π₁ t = applyPermToTerm π₂ t
  | .slot s => congrArg SlottedTerm.slot (heq s)
  | .const _ => rfl
  | .unary op a => congrArg (SlottedTerm.unary op) (applyPermToTerm_congr heq a)
  | .app op l r => by
      dsimp [applyPermToTerm]
      rw [applyPermToTerm_congr heq l, applyPermToTerm_congr heq r]
  | .bind b body => by
      dsimp [applyPermToTerm]
      rw [heq b, applyPermToTerm_congr heq body]

private theorem rawFreeSlots_sub_rawAllSlots :
    ∀ (t : SlottedTerm) (s : Nat), s ∈ rawFreeSlots t → s ∈ rawAllSlots t
  | .slot _, _, h => h
  | .const _, _, h => by cases h
  | .unary _ a, s, h => rawFreeSlots_sub_rawAllSlots a s h
  | .app _ l r, s, h => by
      dsimp [rawFreeSlots, rawAllSlots] at *
      cases (mem_append_iff s _ _).mp h with
      | inl hl => exact (mem_append_iff s _ _).mpr (Or.inl (rawFreeSlots_sub_rawAllSlots l s hl))
      | inr hr => exact (mem_append_iff s _ _).mpr (Or.inr (rawFreeSlots_sub_rawAllSlots r s hr))
  | .bind b body, s, h => by
      dsimp [rawFreeSlots, rawAllSlots] at *
      exact List.Mem.tail b (rawFreeSlots_sub_rawAllSlots body s ((mem_filterNeNat_iff b s _).mp h).1)

private theorem filterNeNat_map_eq (b b' : Nat) (f : Nat → Nat) (xs : List Nat)
    (hfb : f b = b') (hkeep : ∀ x, x ∈ xs → x ≠ b → f x ≠ b') :
    filterNeNat b' (xs.map f) = (filterNeNat b xs).map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      dsimp [List.map, filterNeNat]
      by_cases hxb : x = b
      · subst hxb
        rw [beq_nat_self x, hfb, beq_nat_self b', if_true_eq, if_true_eq]
        exact ih (fun y hy => hkeep y (List.Mem.tail x hy))
      · have hfxne : f x ≠ b' := hkeep x (List.Mem.head rest) hxb
        rw [beq_nat_false_of_ne hxb, beq_nat_false_of_ne hfxne, if_false_eq, if_false_eq]
        dsimp [List.map]
        exact congrArg (List.cons (f x)) (ih (fun y hy => hkeep y (List.Mem.tail x hy)))

private theorem map_congr_mem {α β : Type u} {f g : α → β} :
    ∀ xs : List α, (∀ x, x ∈ xs → f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | a :: rest, h => by
      dsimp [List.map]
      rw [h a (List.Mem.head rest), map_congr_mem rest (fun x hx => h x (List.Mem.tail a hx))]

private theorem rawFreeSlots_renameUnder (sOld sNew : Nat) (hNe : sOld ≠ sNew) :
    ∀ (t : SlottedTerm) (env : SlotPerm) (nf : Nat),
      (∀ x, x ∈ rawAllSlots t → x < nf) →
      sNew < nf →
      (∀ x, x ∈ rawFreeSlots t → applyPerm env x < nf) →
      (∀ x b, x ∈ rawFreeSlots t → b ∈ rawAllSlots t → x ≠ b → b ≠ sNew → applyPerm env x ≠ b) →
      rawFreeSlots (renameUnder sOld sNew env nf t) = (rawFreeSlots t).map (applyPerm env)
  | .slot s, _, _, _, _, _, _ => rfl
  | .const _, _, _, _, _, _, _ => rfl
  | .unary _ a, env, nf, hall, hsn, hfree, hnocap =>
      rawFreeSlots_renameUnder sOld sNew hNe a env nf hall hsn hfree hnocap
  | .app _ l r, env, nf, hall, hsn, hfree, hnocap => by
      dsimp [renameUnder, rawFreeSlots]
      rw [list_map_append]
      have hl := rawFreeSlots_renameUnder sOld sNew hNe l env nf
        (fun x hx => hall x ((mem_append_iff x _ _).mpr (Or.inl hx)))
        hsn
        (fun x hx => hfree x ((mem_append_iff x _ _).mpr (Or.inl hx)))
        (fun x b hx hb => hnocap x b ((mem_append_iff x _ _).mpr (Or.inl hx))
          ((mem_append_iff b _ _).mpr (Or.inl hb)))
      have hr := rawFreeSlots_renameUnder sOld sNew hNe r env nf
        (fun x hx => hall x ((mem_append_iff x _ _).mpr (Or.inr hx)))
        hsn
        (fun x hx => hfree x ((mem_append_iff x _ _).mpr (Or.inr hx)))
        (fun x b hx hb => hnocap x b ((mem_append_iff x _ _).mpr (Or.inr hx))
          ((mem_append_iff b _ _).mpr (Or.inr hb)))
      rw [hl, hr]
  | .bind b body, env, nf, hall, hsn, hfree, hnocap => by
      dsimp [renameUnder, rawFreeSlots]
      have hallBody : ∀ x, x ∈ rawAllSlots body → x < nf :=
        fun x hx => hall x (List.Mem.tail b hx)
      have hbLt : b < nf := hall b (List.Mem.head (rawAllSlots body))
      by_cases hbo : b = sOld
      · subst hbo
        rw [beq_nat_self b, if_true_eq]
        dsimp [rawFreeSlots]
        have hih := rawFreeSlots_renameUnder b sNew hNe body ((b, b) :: env) nf hallBody hsn
          (fun x hx => by
            dsimp [applyPerm]
            by_cases hxb : x = b
            · subst hxb; rw [beq_nat_self x, if_true_eq]; exact hbLt
            · rw [beq_nat_false_of_ne hxb, if_false_eq]
              exact hfree x ((mem_filterNeNat_iff b x _).mpr ⟨hx, hxb⟩))
          (fun x b2 hx hb2 hxb2 hb2ne => by
            dsimp [applyPerm]
            by_cases hxb : x = b
            · subst hxb; rw [beq_nat_self x, if_true_eq]; exact hxb2
            · rw [beq_nat_false_of_ne hxb, if_false_eq]
              exact hnocap x b2 ((mem_filterNeNat_iff b x _).mpr ⟨hx, hxb⟩)
                (List.Mem.tail b hb2) hxb2 hb2ne)
        rw [hih]
        rw [filterNeNat_map_eq b b (applyPerm ((b, b) :: env)) (rawFreeSlots body)
          (by dsimp [applyPerm]; rw [beq_nat_self b, if_true_eq])
          (fun x hx hxb => by
            dsimp [applyPerm]
            rw [beq_nat_false_of_ne hxb, if_false_eq]
            exact hnocap x b ((mem_filterNeNat_iff b x _).mpr ⟨hx, hxb⟩)
              (List.Mem.head (rawAllSlots body)) hxb hNe)]
        exact map_congr_mem (filterNeNat b (rawFreeSlots body)) (fun x hx => by
          dsimp [applyPerm]
          rw [beq_nat_false_of_ne ((mem_filterNeNat_iff b x _).mp hx).2, if_false_eq])
      · rw [beq_nat_false_of_ne hbo, if_false_eq]
        by_cases hbn : b = sNew
        · subst hbn
          rw [beq_nat_self b, if_true_eq]
          dsimp [rawFreeSlots]
          have hih := rawFreeSlots_renameUnder sOld b hNe body ((b, nf) :: env) (nf + 1)
            (fun x hx => Nat.lt_trans (hallBody x hx) (Nat.lt_succ_self nf))
            (Nat.lt_trans hsn (Nat.lt_succ_self nf))
            (fun x hx => by
              dsimp [applyPerm]
              by_cases hxb : x = b
              · subst hxb; rw [beq_nat_self x, if_true_eq]; exact Nat.lt_succ_self nf
              · rw [beq_nat_false_of_ne hxb, if_false_eq]
                exact Nat.lt_trans (hfree x ((mem_filterNeNat_iff b x _).mpr ⟨hx, hxb⟩))
                  (Nat.lt_succ_self nf))
            (fun x b2 hx hb2 hxb2 hb2ne => by
              dsimp [applyPerm]
              by_cases hxb : x = b
              · subst hxb; rw [beq_nat_self x, if_true_eq]
                exact fun heq => Nat.lt_irrefl nf (heq ▸ hallBody b2 hb2)
              · rw [beq_nat_false_of_ne hxb, if_false_eq]
                exact hnocap x b2 ((mem_filterNeNat_iff b x _).mpr ⟨hx, hxb⟩)
                  (List.Mem.tail b hb2) hxb2 hb2ne)
          rw [hih]
          rw [filterNeNat_map_eq b nf (applyPerm ((b, nf) :: env)) (rawFreeSlots body)
            (by dsimp [applyPerm]; rw [beq_nat_self b, if_true_eq])
            (fun x hx hxb => by
              dsimp [applyPerm]
              rw [beq_nat_false_of_ne hxb, if_false_eq]
              exact nat_ne_of_lt (hfree x ((mem_filterNeNat_iff b x _).mpr ⟨hx, hxb⟩)))]
          exact map_congr_mem (filterNeNat b (rawFreeSlots body)) (fun x hx => by
            dsimp [applyPerm]
            rw [beq_nat_false_of_ne ((mem_filterNeNat_iff b x _).mp hx).2, if_false_eq])
        · rw [beq_nat_false_of_ne hbn, if_false_eq]
          dsimp [rawFreeSlots]
          have hih := rawFreeSlots_renameUnder sOld sNew hNe body ((b, b) :: env) nf hallBody hsn
            (fun x hx => by
              dsimp [applyPerm]
              by_cases hxb : x = b
              · subst hxb; rw [beq_nat_self x, if_true_eq]; exact hbLt
              · rw [beq_nat_false_of_ne hxb, if_false_eq]
                exact hfree x ((mem_filterNeNat_iff b x _).mpr ⟨hx, hxb⟩))
            (fun x b2 hx hb2 hxb2 hb2ne => by
              dsimp [applyPerm]
              by_cases hxb : x = b
              · subst hxb; rw [beq_nat_self x, if_true_eq]; exact hxb2
              · rw [beq_nat_false_of_ne hxb, if_false_eq]
                exact hnocap x b2 ((mem_filterNeNat_iff b x _).mpr ⟨hx, hxb⟩)
                  (List.Mem.tail b hb2) hxb2 hb2ne)
          rw [hih]
          rw [filterNeNat_map_eq b b (applyPerm ((b, b) :: env)) (rawFreeSlots body)
            (by dsimp [applyPerm]; rw [beq_nat_self b, if_true_eq])
            (fun x hx hxb => by
              dsimp [applyPerm]
              rw [beq_nat_false_of_ne hxb, if_false_eq]
              exact hnocap x b ((mem_filterNeNat_iff b x _).mpr ⟨hx, hxb⟩)
                (List.Mem.head (rawAllSlots body)) hxb hbn)]
          exact map_congr_mem (filterNeNat b (rawFreeSlots body)) (fun x hx => by
            dsimp [applyPerm]
            rw [beq_nat_false_of_ne ((mem_filterNeNat_iff b x _).mp hx).2, if_false_eq])

/-- Theorem 16 (Headline): Capture-avoiding alpha-renaming preserves effective free-slot support
    exactness (`effSupport (renameSlot t sOld sNew) = replaceSlot (effSupport t) sOld sNew`). -/
theorem slot_rename_no_capture (t : SlottedTerm) (sOld sNew : Nat) :
    effSupport (renameSlot t sOld sNew) = replaceSlot (effSupport t) sOld sNew := by
  dsimp [renameSlot, effSupport, replaceSlot]
  by_cases hEq : sOld = sNew
  · subst hEq
    rw [beq_nat_self sOld, if_true_eq]
    apply sortUniqueNat_eq_of_mem_iff
    intro z
    constructor
    · intro hz
      apply (mem_map_iff (replaceNat sOld sOld) z _).mpr
      refine ⟨z, (sortUniqueNat_mem z _).mpr hz, ?_⟩
      dsimp [replaceNat]
      by_cases hzo : z = sOld
      · subst hzo; rw [beq_nat_self z, if_true_eq]
      · rw [beq_nat_false_of_ne hzo, if_false_eq]
    · intro hm
      let ⟨x, hx, hfx⟩ := (mem_map_iff (replaceNat sOld sOld) z _).mp hm
      dsimp [replaceNat] at hfx
      by_cases hxo : x = sOld
      · subst hxo
        rw [beq_nat_self x, if_true_eq] at hfx
        subst hfx
        exact (sortUniqueNat_mem x _).mp hx
      · rw [beq_nat_false_of_ne hxo, if_false_eq] at hfx
        subst hfx
        exact (sortUniqueNat_mem x _).mp hx
  · rw [beq_nat_false_of_ne hEq, if_false_eq]
    let m := maxNat (sOld :: sNew :: rawAllSlots t)
    have hltOf : ∀ x, x ∈ sOld :: sNew :: rawAllSlots t → x < 1 + m := by
      intro x hx
      have hle : x ≤ m := maxNat_ge_mem x _ hx
      rw [Nat.add_comm]
      exact Nat.lt_succ_of_le hle
    have hsn : sNew < 1 + m := hltOf sNew (List.Mem.tail sOld (List.Mem.head (rawAllSlots t)))
    have hall : ∀ x, x ∈ rawAllSlots t → x < 1 + m :=
      fun x hx => hltOf x (List.Mem.tail sOld (List.Mem.tail sNew hx))
    have hraw := rawFreeSlots_renameUnder sOld sNew hEq t [(sOld, sNew)] (1 + m) hall hsn
      (fun x hx => by
        dsimp [applyPerm]
        by_cases hxo : x = sOld
        · subst hxo; rw [beq_nat_self x, if_true_eq]; exact hsn
        · rw [beq_nat_false_of_ne hxo, if_false_eq]
          exact hall x (rawFreeSlots_sub_rawAllSlots t x hx))
      (fun x b _ _ hxb hbne => by
        dsimp [applyPerm]
        by_cases hxo : x = sOld
        · subst hxo; rw [beq_nat_self x, if_true_eq]; exact fun h => hbne h.symm
        · rw [beq_nat_false_of_ne hxo, if_false_eq]; exact hxb)
    rw [hraw]
    apply sortUniqueNat_eq_of_mem_iff
    intro z
    have hfunEq : ∀ x, applyPerm [(sOld, sNew)] x = replaceNat sOld sNew x := fun _ => rfl
    constructor
    · intro hm
      let ⟨x, hx, hfx⟩ := (mem_map_iff (applyPerm [(sOld, sNew)]) z _).mp hm
      exact (mem_map_iff (replaceNat sOld sNew) z _).mpr ⟨x, (sortUniqueNat_mem x _).mpr hx, (hfunEq x).symm.trans hfx⟩
    · intro hm
      let ⟨x, hx, hfx⟩ := (mem_map_iff (replaceNat sOld sNew) z _).mp hm
      exact (mem_map_iff (applyPerm [(sOld, sNew)]) z _).mpr ⟨x, (sortUniqueNat_mem x _).mp hx, (hfunEq x).trans hfx⟩

-- =============================================================================
-- 3. Incremental DRed Symmetry Deletion & Rebuild Equivalence (Theorems 17..20)
-- =============================================================================

private theorem activeClassIds_mem (c : Nat) :
    ∀ edges : List SymEdge, c ∈ activeClassIds edges ↔ ∃ e, e ∈ edges ∧ e.classId = c
  | [] => ⟨(fun h => by cases h), (fun ⟨_, hm, _⟩ => by cases hm)⟩
  | e :: rest => by
      dsimp [activeClassIds]
      constructor
      · intro h
        cases (insertSortedNat_mem e.classId c _).mp h with
        | inl hce => exact ⟨e, List.Mem.head rest, hce.symm⟩
        | inr hr =>
            let ⟨e', hm', hcid⟩ := (activeClassIds_mem c rest).mp hr
            exact ⟨e', List.Mem.tail e hm', hcid⟩
      · intro ⟨e', hm', hcid⟩
        apply (insertSortedNat_mem e.classId c _).mpr
        cases hm' with
        | head => exact Or.inl hcid.symm
        | tail _ ht => exact Or.inr ((activeClassIds_mem c rest).mpr ⟨e', ht, hcid⟩)

private theorem activeClassIds_ordered :
    ∀ edges : List SymEdge,
      ∀ (p : List Nat) (a : Nat) (as : List Nat), activeClassIds edges = p ++ a :: as → ∀ z, z ∈ as → a < z
  | [] => by
      intro p a as h
      cases p with
      | nil => cases h
      | cons _ _ => cases h
  | e :: rest =>
      insertSortedNat_ordered e.classId (activeClassIds rest) (activeClassIds_ordered rest)

private theorem affectedClassesByEdge_mem (eid c : Nat) :
    ∀ edges : List SymEdge, c ∈ affectedClassesByEdge edges eid ↔ HasClassEdge edges eid c
  | [] => ⟨(fun h => by cases h), (fun ⟨_, hm, _, _⟩ => by cases hm)⟩
  | e :: rest => by
      dsimp [affectedClassesByEdge]
      by_cases he : e.edgeId = eid
      · rw [he, beq_nat_self eid, if_true_eq]
        constructor
        · intro h
          cases (insertSortedNat_mem e.classId c _).mp h with
          | inl hce => exact ⟨e, List.Mem.head rest, he, hce.symm⟩
          | inr hr =>
              let ⟨e', hm', heid', hcid'⟩ := (affectedClassesByEdge_mem eid c rest).mp hr
              exact ⟨e', List.Mem.tail e hm', heid', hcid'⟩
        · intro ⟨e', hm', heid', hcid'⟩
          apply (insertSortedNat_mem e.classId c _).mpr
          cases hm' with
          | head => exact Or.inl hcid'.symm
          | tail _ ht => exact Or.inr ((affectedClassesByEdge_mem eid c rest).mpr ⟨e', ht, heid', hcid'⟩)
      · rw [beq_nat_false_of_ne he, if_false_eq]
        constructor
        · intro hr
          let ⟨e', hm', heid', hcid'⟩ := (affectedClassesByEdge_mem eid c rest).mp hr
          exact ⟨e', List.Mem.tail e hm', heid', hcid'⟩
        · intro ⟨e', hm', heid', hcid'⟩
          cases hm' with
          | head => exact False.elim (he heid')
          | tail _ ht => exact (affectedClassesByEdge_mem eid c rest).mpr ⟨e', ht, heid', hcid'⟩

private theorem hasAnyEdgeForClass_iff (c : Nat) :
    ∀ edges : List SymEdge, hasAnyEdgeForClass edges c = true ↔ ∃ e, e ∈ edges ∧ e.classId = c
  | [] => ⟨(fun h => by cases h), (fun ⟨_, hm, _⟩ => by cases hm)⟩
  | e :: rest => by
      dsimp [hasAnyEdgeForClass]
      by_cases hc : e.classId = c
      · rw [hc, beq_nat_self c, if_true_eq]
        exact ⟨fun _ => ⟨e, List.Mem.head rest, hc⟩, fun _ => rfl⟩
      · rw [beq_nat_false_of_ne hc, if_false_eq]
        constructor
        · intro hr
          let ⟨e', hm', hc'⟩ := (hasAnyEdgeForClass_iff c rest).mp hr
          exact ⟨e', List.Mem.tail e hm', hc'⟩
        · intro ⟨e', hm', hc'⟩
          cases hm' with
          | head => exact False.elim (hc hc')
          | tail _ ht => exact (hasAnyEdgeForClass_iff c rest).mpr ⟨e', ht, hc'⟩

private theorem mem_filterEdgesNe_iff (eid : Nat) (e : SymEdge) :
    ∀ edges : List SymEdge, e ∈ filterEdgesNe edges eid ↔ e ∈ edges ∧ e.edgeId ≠ eid
  | [] => ⟨(fun h => by cases h), (fun ⟨h, _⟩ => by cases h)⟩
  | x :: rest => by
      dsimp [filterEdgesNe]
      by_cases hx : x.edgeId = eid
      · rw [hx, beq_nat_self eid, if_true_eq]
        constructor
        · intro hr
          let ⟨h1, h2⟩ := (mem_filterEdgesNe_iff eid e rest).mp hr
          exact ⟨List.Mem.tail x h1, h2⟩
        · intro ⟨h1, h2⟩
          cases h1 with
          | head => exact False.elim (h2 hx)
          | tail _ ht => exact (mem_filterEdgesNe_iff eid e rest).mpr ⟨ht, h2⟩
      · rw [beq_nat_false_of_ne hx, if_false_eq]
        constructor
        · intro h
          cases h with
          | head => exact ⟨List.Mem.head rest, hx⟩
          | tail _ ht =>
              let ⟨h1, h2⟩ := (mem_filterEdgesNe_iff eid e rest).mp ht
              exact ⟨List.Mem.tail x h1, h2⟩
        · intro ⟨h1, h2⟩
          cases h1 with
          | head => exact List.Mem.head _
          | tail _ ht => exact List.Mem.tail x ((mem_filterEdgesNe_iff eid e rest).mpr ⟨ht, h2⟩)

private theorem edgesOfClass_filterEdgesNe_unaffected (eid c : Nat) :
    ∀ edges : List SymEdge, ¬ HasClassEdge edges eid c →
      edgesOfClass (filterEdgesNe edges eid) c = edgesOfClass edges c
  | [], _ => rfl
  | e :: rest, hnot => by
      dsimp [filterEdgesNe]
      have hrest : ¬ HasClassEdge rest eid c :=
        fun ⟨x, hx, he, hc⟩ => hnot ⟨x, List.Mem.tail e hx, he, hc⟩
      by_cases heid : e.edgeId = eid
      · rw [heid, beq_nat_self eid, if_true_eq]
        have hne : e.classId ≠ c := fun hc => hnot ⟨e, List.Mem.head rest, heid, hc⟩
        dsimp [edgesOfClass]
        rw [beq_nat_false_of_ne hne, if_false_eq]
        exact edgesOfClass_filterEdgesNe_unaffected eid c rest hrest
      · rw [beq_nat_false_of_ne heid, if_false_eq]
        dsimp [edgesOfClass]
        cases (e.classId == c)
        · rw [if_false_eq, if_false_eq]
          exact edgesOfClass_filterEdgesNe_unaffected eid c rest hrest
        · rw [if_true_eq, if_true_eq]
          exact congrArg (List.cons e) (edgesOfClass_filterEdgesNe_unaffected eid c rest hrest)

private theorem incrementalUpdateSyms_rebuildClassSymsFor
    (edges edges' : List SymEdge) (affected : List Nat)
    (hUnaff : ∀ c, c ∉ affected → edgesOfClass edges' c = edgesOfClass edges c)
    (hUnaffKeep : ∀ c, c ∈ activeClassIds edges → c ∉ affected → hasAnyEdgeForClass edges' c = true) :
    ∀ cs : List Nat,
      (∀ c, c ∈ cs → c ∈ activeClassIds edges) →
      incrementalUpdateSyms edges' affected (rebuildClassSymsFor edges cs) =
        rebuildClassSymsFor edges' (cs.filter (hasAnyEdgeForClass edges'))
  | [], _ => rfl
  | c :: rest, hsub => by
      dsimp [rebuildClassSymsFor, incrementalUpdateSyms, List.filter]
      have hrest := incrementalUpdateSyms_rebuildClassSymsFor edges edges' affected hUnaff hUnaffKeep
        rest (fun x hx => hsub x (List.Mem.tail c hx))
      cases hm : memNat c affected
      · rw [if_false_eq]
        have hnot : c ∉ affected := (memNat_false_iff c affected).mp hm
        have hhas : hasAnyEdgeForClass edges' c = true :=
          hUnaffKeep c (hsub c (List.Mem.head rest)) hnot
        rw [hhas]
        dsimp [rebuildClassSymsFor]
        have heqSub : computeClassSubgroup edges c = computeClassSubgroup edges' c := by
          dsimp [computeClassSubgroup]
          rw [hUnaff c hnot]
        rw [heqSub, hrest]
      · rw [if_true_eq]
        cases hhas : hasAnyEdgeForClass edges' c
        · rw [if_false_eq]; exact hrest
        · rw [if_true_eq]
          dsimp [rebuildClassSymsFor]
          exact congrArg (List.cons (c, computeClassSubgroup edges' c)) hrest

private theorem filter_ordered_preserve (p : Nat → Bool) :
    ∀ xs : List Nat,
      (∀ (pre : List Nat) (a : Nat) (as : List Nat), xs = pre ++ a :: as → ∀ z, z ∈ as → a < z) →
      (∀ (pre : List Nat) (a : Nat) (as : List Nat), xs.filter p = pre ++ a :: as → ∀ z, z ∈ as → a < z)
  | [], _ => by
      intro pre a as h; cases pre with | nil => cases h | cons _ _ => cases h
  | x :: rest, hord => by
      have hrest := filter_ordered_preserve p rest
        (fun pre a as hr => hord (x :: pre) a as (congrArg (List.cons x) hr))
      dsimp [List.filter]
      cases hp : p x
      · exact hrest
      · intro pre a as h z hz
        cases pre with
        | nil =>
            injection h with ha has
            subst ha; subst has
            have hzrest : z ∈ rest := by
              clear hord hrest hp
              induction rest with
              | nil => cases hz
              | cons r rs ihr =>
                  dsimp [List.filter] at hz
                  cases hpr : p r <;> rw [hpr] at hz
                  · exact List.Mem.tail r (ihr hz)
                  · cases hz with
                    | head => exact List.Mem.head rs
                    | tail _ ht => exact List.Mem.tail r (ihr ht)
            exact hord [] x rest rfl z hzrest
        | cons p0 ps =>
            injection h with _ htail
            exact hrest ps a as htail z hz

private theorem mem_list_filter_iff {α : Type u} (p : α → Bool) (x : α) :
    ∀ xs : List α, x ∈ xs.filter p ↔ x ∈ xs ∧ p x = true
  | [] => ⟨(fun h => by cases h), (fun ⟨h, _⟩ => by cases h)⟩
  | a :: rest => by
      dsimp [List.filter]
      cases hp : p a
      · constructor
        · intro h
          let ⟨h1, h2⟩ := (mem_list_filter_iff p x rest).mp h
          exact ⟨List.Mem.tail a h1, h2⟩
        · intro ⟨h1, h2⟩
          cases h1 with
          | head => rw [hp] at h2; cases h2
          | tail _ ht => exact (mem_list_filter_iff p x rest).mpr ⟨ht, h2⟩
      · constructor
        · intro h
          cases h with
          | head => exact ⟨List.Mem.head rest, hp⟩
          | tail _ ht =>
              let ⟨h1, h2⟩ := (mem_list_filter_iff p x rest).mp ht
              exact ⟨List.Mem.tail a h1, h2⟩
        · intro ⟨h1, h2⟩
          cases h1 with
          | head => exact List.Mem.head _
          | tail _ ht => exact List.Mem.tail a ((mem_list_filter_iff p x rest).mpr ⟨ht, h2⟩)

/-- Theorem 17 (Headline): Incremental DRed slotted edge deletion matches full rebuild bit-exact. -/
theorem dred_slot_delete_matches_rebuild (g : SlottedEGraph) (e : Nat)
    (hwf : SlottedWf g) :
    activeSymmetries (dredDeleteSlotEdge g e) = activeSymmetries (rebuildSlotted (removeEdge g e)) := by
  dsimp [activeSymmetries, dredDeleteSlotEdge, rebuildSlotted, removeEdge, rebuildClassSyms]
  rw [hwf.2.2]
  dsimp [rebuildClassSyms]
  let edges' := filterEdgesNe g.edges e
  let aff := affectedClassesByEdge g.edges e
  have hUnaff : ∀ c, c ∉ aff → edgesOfClass edges' c = edgesOfClass g.edges c := by
    intro c hnot
    exact edgesOfClass_filterEdgesNe_unaffected e c g.edges
      (fun hhas => hnot ((affectedClassesByEdge_mem e c g.edges).mpr hhas))
  have hUnaffKeep : ∀ c, c ∈ activeClassIds g.edges → c ∉ aff → hasAnyEdgeForClass edges' c = true := by
    intro c hcin hnot
    let ⟨x, hxm, hxc⟩ := (activeClassIds_mem c g.edges).mp hcin
    have hxne : x.edgeId ≠ e := fun heid =>
      hnot ((affectedClassesByEdge_mem e c g.edges).mpr ⟨x, hxm, heid, hxc⟩)
    exact (hasAnyEdgeForClass_iff c edges').mpr ⟨x, (mem_filterEdgesNe_iff e x g.edges).mpr ⟨hxm, hxne⟩, hxc⟩
  rw [incrementalUpdateSyms_rebuildClassSymsFor g.edges edges' aff hUnaff hUnaffKeep
    (activeClassIds g.edges) (fun _ h => h)]
  have hord1 := filter_ordered_preserve (hasAnyEdgeForClass edges') (activeClassIds g.edges)
    (activeClassIds_ordered g.edges)
  have hord2 := activeClassIds_ordered edges'
  have hlistEq : (activeClassIds g.edges).filter (hasAnyEdgeForClass edges') = activeClassIds edges' := by
    refine sorted_lt_eq_of_mem_iff _ _ (fun x xs hx => hord1 [] x xs hx) hord1 hord2 ?_
    intro c
    constructor
    · intro h
      have h2 := ((mem_list_filter_iff (hasAnyEdgeForClass edges') c _).mp h).2
      exact (activeClassIds_mem c edges').mpr ((hasAnyEdgeForClass_iff c edges').mp h2)
    · intro h
      let ⟨x, hx', hxc⟩ := (activeClassIds_mem c edges').mp h
      exact (mem_list_filter_iff (hasAnyEdgeForClass edges') c _).mpr
        ⟨(activeClassIds_mem c g.edges).mpr ⟨x, ((mem_filterEdgesNe_iff e x g.edges).mp hx').1, hxc⟩,
         (hasAnyEdgeForClass_iff c edges').mpr ⟨x, hx', hxc⟩⟩
  rw [hlistEq]

/-- Theorem 18: Incremental DRed slotted edge deletion preserves `SlottedWf`. -/
theorem dred_slot_delete_preserves_wf (g : SlottedEGraph) (e : Nat)
    (hwf : SlottedWf g) : SlottedWf (dredDeleteSlotEdge g e) := by
  have hmatch := dred_slot_delete_matches_rebuild g e hwf
  dsimp [activeSymmetries, rebuildSlotted, removeEdge] at hmatch
  refine ⟨hwf.1, ?_, hmatch⟩
  intro x hx
  exact hwf.2.1 x ((mem_filterEdgesNe_iff e x g.edges).mp hx).1

private theorem lookupClassSyms_rebuildClassSymsFor (edges : List SymEdge) (c : Nat) :
    ∀ cs : List Nat,
      lookupClassSyms (rebuildClassSymsFor edges cs) c =
        if memNat c cs then computeClassSubgroup edges c else [[]]
  | [] => rfl
  | c0 :: rest => by
      by_cases hc : c0 = c
      · subst hc
        have hm : memNat c0 (c0 :: rest) = true := by
          dsimp [memNat]; rw [bool_ite_true (beq_nat_self c0)]
        have hl : lookupClassSyms (rebuildClassSymsFor edges (c0 :: rest)) c0 = computeClassSubgroup edges c0 := by
          dsimp [rebuildClassSymsFor, lookupClassSyms]; rw [bool_ite_true (beq_nat_self c0)]
        rw [hl, bool_ite_true hm]
      · have hne : c ≠ c0 := fun h => hc h.symm
        have hm : memNat c (c0 :: rest) = memNat c rest := by
          dsimp [memNat]; rw [bool_ite_false (beq_nat_false_of_ne hne)]
        have hl : lookupClassSyms (rebuildClassSymsFor edges (c0 :: rest)) c =
            lookupClassSyms (rebuildClassSymsFor edges rest) c := by
          dsimp [rebuildClassSymsFor, lookupClassSyms]; rw [bool_ite_false (beq_nat_false_of_ne hc)]
        rw [hl, hm]
        exact lookupClassSyms_rebuildClassSymsFor edges c rest

/-- Theorem 19: Deleting edge `e` leaves active symmetries of every unaffected class unchanged. -/
theorem dred_slot_delete_unaffected_class (g : SlottedEGraph) (e c : Nat)
    (hwf : SlottedWf g) (hUnaff : ¬ HasClassEdge g.edges e c) :
    activeSymmetriesOf (dredDeleteSlotEdge g e) c = activeSymmetriesOf g c := by
  have hmatch := dred_slot_delete_matches_rebuild g e hwf
  dsimp [activeSymmetriesOf]
  dsimp [activeSymmetries, rebuildSlotted, removeEdge] at hmatch
  rw [hmatch, hwf.2.2]
  dsimp [rebuildClassSyms]
  rw [lookupClassSyms_rebuildClassSymsFor, lookupClassSyms_rebuildClassSymsFor]
  have heqEdges := edgesOfClass_filterEdgesNe_unaffected e c g.edges hUnaff
  have hsubEq : computeClassSubgroup (filterEdgesNe g.edges e) c = computeClassSubgroup g.edges c := by
    dsimp [computeClassSubgroup]; rw [heqEdges]
  have hmemEq : memNat c (activeClassIds (filterEdgesNe g.edges e)) = memNat c (activeClassIds g.edges) := by
    cases h1 : memNat c (activeClassIds (filterEdgesNe g.edges e)) <;>
    cases h2 : memNat c (activeClassIds g.edges)
    · rfl
    · let ⟨x, hxm, hxc⟩ := (activeClassIds_mem c g.edges).mp ((memNat_iff c _).mp h2)
      have hxne : x.edgeId ≠ e := fun heid => hUnaff ⟨x, hxm, heid, hxc⟩
      have hin : c ∈ activeClassIds (filterEdgesNe g.edges e) :=
        (activeClassIds_mem c _).mpr ⟨x, (mem_filterEdgesNe_iff e x g.edges).mpr ⟨hxm, hxne⟩, hxc⟩
      have ht := (memNat_iff c _).mpr hin
      rw [h1] at ht; cases ht
    · let ⟨x, hxm, hxc⟩ := (activeClassIds_mem c _).mp ((memNat_iff c _).mp h1)
      have hin : c ∈ activeClassIds g.edges :=
        (activeClassIds_mem c g.edges).mpr ⟨x, ((mem_filterEdgesNe_iff e x g.edges).mp hxm).1, hxc⟩
      have ht := (memNat_iff c _).mpr hin
      rw [h2] at ht; cases ht
    · rfl
  rw [hmemEq, hsubEq]

/-- Theorem 20: Any finite sequence of incremental DRed slot deletions matches batch rebuild. -/
theorem dred_slot_delete_seq_matches_rebuild (es : List Nat) :
    ∀ g : SlottedEGraph, SlottedWf g →
      activeSymmetries (dredDeleteSlotEdges g es) = activeSymmetries (rebuildSlotted (removeEdges g es)) := by
  induction es with
  | nil =>
      intro g hwf
      dsimp [dredDeleteSlotEdges, removeEdges, rebuildSlotted, activeSymmetries]
      exact hwf.2.2
  | cons e rest ih =>
      intro g hwf
      dsimp [dredDeleteSlotEdges, removeEdges]
      have hwf1 := dred_slot_delete_preserves_wf g e hwf
      have h1 := ih (dredDeleteSlotEdge g e) hwf1
      have hEdgesEq : ∀ (ls : List Nat) (g1 g2 : SlottedEGraph),
          g1.edges = g2.edges → (removeEdges g1 ls).edges = (removeEdges g2 ls).edges := by
        intro ls
        induction ls with
        | nil => intro g1 g2 he; exact he
        | cons x xs ihx =>
            intro g1 g2 he
            exact ihx (removeEdge g1 x) (removeEdge g2 x) (congrArg (fun es => filterEdgesNe es x) he)
      have hre : (removeEdges (dredDeleteSlotEdge g e) rest).edges = (removeEdges (removeEdge g e) rest).edges :=
        hEdgesEq rest (dredDeleteSlotEdge g e) (removeEdge g e) rfl
      rw [h1]
      dsimp [activeSymmetries, rebuildSlotted]
      rw [hre]

-- =============================================================================
-- 4. Subgroup Closure Soundness & Canonical Least-Orbit Invariance (Theorems 21..24)
-- =============================================================================

private theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  dsimp [cmpNat]
  by_cases h1 : a < b
  · rw [ite_pos h1]
    exact ⟨(fun h => by cases h), (fun h => False.elim (Nat.lt_irrefl a (h ▸ h1)))⟩
  · rw [ite_neg h1]
    by_cases h2 : b < a
    · rw [ite_pos h2]
      exact ⟨(fun h => by cases h), (fun h => False.elim (Nat.lt_irrefl a (h ▸ h2)))⟩
    · rw [ite_neg h2]
      exact ⟨fun _ => Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1), fun _ => rfl⟩

private theorem cmpNat_lt_gt (a b : Nat) : cmpNat a b = .lt ↔ cmpNat b a = .gt := by
  dsimp [cmpNat]
  by_cases h1 : a < b
  · rw [ite_pos h1, ite_neg (fun hba => Nat.lt_irrefl a (Nat.lt_trans h1 hba)), ite_pos h1]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [ite_neg h1]
    by_cases h2 : b < a
    · rw [ite_pos h2, ite_pos h2]
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · rw [ite_neg h2, ite_neg h2, ite_neg h1]
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

private theorem cmpNat_trans {a b c : Nat} (h1 : cmpNat a b = .lt) (h2 : cmpNat b c = .lt) :
    cmpNat a c = .lt := by
  dsimp [cmpNat] at *
  by_cases hab : a < b
  · by_cases hbc : b < c
    · rw [ite_pos (Nat.lt_trans hab hbc)]
    · rw [ite_neg hbc] at h2
      by_cases hcb : c < b
      · rw [ite_pos hcb] at h2; cases h2
      · rw [ite_neg hcb] at h2; cases h2
  · rw [ite_neg hab] at h1
    by_cases hba : b < a
    · rw [ite_pos hba] at h1; cases h1
    · rw [ite_neg hba] at h1; cases h1

private theorem cmpPair_eq_iff (p1 p2 : Nat × Nat) : cmpPair p1 p2 = .eq ↔ p1 = p2 := by
  cases p1 with
  | mk a1 b1 =>
      cases p2 with
      | mk a2 b2 =>
          dsimp [cmpPair]
          cases h1 : cmpNat a1 a2
          · exact ⟨(fun h => by cases h), (fun h => by injection h with ha _; rw [(cmpNat_eq_iff a1 a2).mpr ha] at h1; cases h1)⟩
          · have ha := (cmpNat_eq_iff a1 a2).mp h1
            subst ha
            constructor
            · intro h2; rw [(cmpNat_eq_iff b1 b2).mp h2]
            · intro h; injection h with _ hb; exact (cmpNat_eq_iff b1 b2).mpr hb
          · exact ⟨(fun h => by cases h), (fun h => by injection h with ha _; rw [(cmpNat_eq_iff a1 a2).mpr ha] at h1; cases h1)⟩

private theorem cmpPerm_eq_iff : ∀ (p1 p2 : SlotPerm), cmpPerm p1 p2 = .eq ↔ p1 = p2
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | a :: r1, b :: r2 => by
      dsimp [cmpPerm]
      cases h : cmpPair a b
      · exact ⟨(fun h0 => by cases h0), (fun h0 => by injection h0 with hab _; rw [(cmpPair_eq_iff a b).mpr hab] at h; cases h)⟩
      · have hab := (cmpPair_eq_iff a b).mp h
        subst hab
        constructor
        · intro hr; exact congrArg (List.cons a) ((cmpPerm_eq_iff r1 r2).mp hr)
        · intro heq; injection heq with _ hr; exact (cmpPerm_eq_iff r1 r2).mpr hr
      · exact ⟨(fun h0 => by cases h0), (fun h0 => by injection h0 with hab _; rw [(cmpPair_eq_iff a b).mpr hab] at h; cases h)⟩

private theorem insertSortedPerm_mem (π x : SlotPerm) :
    ∀ xs : List SlotPerm, x ∈ insertSortedPerm π xs ↔ x = π ∨ x ∈ xs
  | [] => ⟨(fun h => by cases h with | head => exact Or.inl rfl | tail _ ht => cases ht),
           (fun h => h.elim (fun he => he ▸ List.Mem.head []) (fun hm => by cases hm))⟩
  | q :: qs => by
      dsimp [insertSortedPerm]
      cases hc : cmpPerm π q
      · constructor
        · intro h; cases h with | head => exact Or.inl rfl | tail _ ht => exact Or.inr ht
        · intro h; exact h.elim (fun he => he ▸ List.Mem.head _) (fun hm => List.Mem.tail π hm)
      · have heq := (cmpPerm_eq_iff π q).mp hc
        subst heq
        constructor
        · intro h; exact Or.inr h
        · intro h; exact h.elim (fun he => he ▸ List.Mem.head qs) (fun hm => hm)
      · constructor
        · intro h
          cases h with
          | head => exact Or.inr (List.Mem.head qs)
          | tail _ ht =>
              cases (insertSortedPerm_mem π x qs).mp ht with
              | inl he => exact Or.inl he
              | inr hm => exact Or.inr (List.Mem.tail q hm)
        · intro h
          cases h with
          | inl he => exact List.Mem.tail q ((insertSortedPerm_mem π x qs).mpr (Or.inl he))
          | inr hm =>
              cases hm with
              | head => exact List.Mem.head _
              | tail _ ht => exact List.Mem.tail q ((insertSortedPerm_mem π x qs).mpr (Or.inr ht))

private theorem expandByGens_sub (gens : List SlotPerm) (p : SlotPerm) :
    ∀ (acc : List SlotPerm) (x : SlotPerm), x ∈ acc → x ∈ expandByGens gens p acc := by
  induction gens with
  | nil => intro acc x hx; exact hx
  | cons g rest ih =>
      intro acc x hx
      dsimp [expandByGens]
      apply ih
      exact (insertSortedPerm_mem _ x _).mpr (Or.inr ((insertSortedPerm_mem _ x _).mpr (Or.inr hx)))

private theorem subgroupStepAux_sub (gens : List SlotPerm) :
    ∀ (todo acc : List SlotPerm) (x : SlotPerm), x ∈ acc → x ∈ subgroupStepAux gens todo acc
  | [], _, _, hx => hx
  | p :: rest, acc, x, hx => subgroupStepAux_sub gens rest _ x (expandByGens_sub gens p acc x hx)

private theorem subgroupClosureLoop_sub (gens : List SlotPerm) :
    ∀ (fuel : Nat) (cur : List SlotPerm) (x : SlotPerm),
      x ∈ cur → x ∈ subgroupClosureLoop gens fuel cur
  | 0, _, _, hx => hx
  | fuel + 1, cur, x, hx => by
      dsimp [subgroupClosureLoop]
      cases ((subgroupStep gens cur).length == cur.length)
      · rw [if_false_eq]
        exact subgroupClosureLoop_sub gens fuel (subgroupStep gens cur) x
          (subgroupStepAux_sub gens cur cur x hx)
      · rw [if_true_eq]; exact hx

/-- Theorem 21: Every computed class symmetry subgroup contains the identity permutation `[]`. -/
theorem subgroup_closure_contains_id (edges : List SymEdge) (c : Nat) :
    [] ∈ computeClassSubgroup edges c := by
  dsimp [computeClassSubgroup]
  exact subgroupClosureLoop_sub _ _ [[]] [] (List.Mem.head [])

private theorem canonBijectiveGens_all_bij :
    ∀ (es : List SymEdge) (σ : SlotPerm), σ ∈ canonBijectiveGens es → isBijection σ
  | [], _, h => by cases h
  | e :: rest, σ, h => by
      dsimp [canonBijectiveGens] at h
      cases hb : isBijectionB e.perm
      · rw [hb, if_false_eq] at h
        exact canonBijectiveGens_all_bij rest σ h
      · rw [hb, if_true_eq] at h
        cases (insertSortedPerm_mem _ σ _).mp h with
        | inl heq =>
            subst heq
            exact isBijection_canonPerm ((isBijectionB_iff e.perm).mp hb)
        | inr hr => exact canonBijectiveGens_all_bij rest σ hr

private theorem expandByGens_all_bij (gens : List SlotPerm) (p : SlotPerm)
    (hgens : ∀ g, g ∈ gens → isBijection g) (hp : isBijection p) :
    ∀ (acc : List SlotPerm), (∀ x, x ∈ acc → isBijection x) →
      ∀ x, x ∈ expandByGens gens p acc → isBijection x := by
  induction gens with
  | nil => intro acc hacc x hx; exact hacc x hx
  | cons g rest ih =>
      intro acc hacc x hx
      dsimp [expandByGens] at hx
      have hg := hgens g (List.Mem.head rest)
      apply ih (fun g' hg' => hgens g' (List.Mem.tail g hg')) _ _ x hx
      intro y hy
      cases (insertSortedPerm_mem _ y _).mp hy with
      | inl heq2 =>
          subst heq2
          exact isBijection_canonPerm (isBijection_permComp (isBijection_permInv hg) hp)
      | inr hy1 =>
          cases (insertSortedPerm_mem _ y _).mp hy1 with
          | inl heq1 =>
              subst heq1
              exact isBijection_canonPerm (isBijection_permComp hg hp)
          | inr hy0 => exact hacc y hy0

private theorem subgroupStepAux_all_bij (gens : List SlotPerm)
    (hgens : ∀ g, g ∈ gens → isBijection g) :
    ∀ (todo acc : List SlotPerm),
      (∀ p, p ∈ todo → isBijection p) →
      (∀ x, x ∈ acc → isBijection x) →
      ∀ x, x ∈ subgroupStepAux gens todo acc → isBijection x
  | [], _, _, hacc, x, hx => hacc x hx
  | p :: rest, acc, htodo, hacc, x, hx =>
      subgroupStepAux_all_bij gens hgens rest _
        (fun q hq => htodo q (List.Mem.tail p hq))
        (expandByGens_all_bij gens p hgens (htodo p (List.Mem.head rest)) acc hacc)
        x hx

private theorem subgroupClosureLoop_all_bij (gens : List SlotPerm)
    (hgens : ∀ g, g ∈ gens → isBijection g) :
    ∀ (fuel : Nat) (cur : List SlotPerm),
      (∀ x, x ∈ cur → isBijection x) →
      ∀ x, x ∈ subgroupClosureLoop gens fuel cur → isBijection x
  | 0, _, hcur, x, hx => hcur x hx
  | fuel + 1, cur, hcur, x, hx => by
      dsimp [subgroupClosureLoop] at hx
      cases hb : ((subgroupStep gens cur).length == cur.length)
      · rw [hb, if_false_eq] at hx
        exact subgroupClosureLoop_all_bij gens hgens fuel (subgroupStep gens cur)
          (subgroupStepAux_all_bij gens hgens cur cur hcur hcur) x hx
      · rw [hb, if_true_eq] at hx
        exact hcur x hx

/-- Theorem 22: Every element in a computed class symmetry subgroup is a bijection. -/
theorem subgroup_closure_all_bijective (edges : List SymEdge) (c : Nat) (σ : SlotPerm)
    (hmem : σ ∈ computeClassSubgroup edges c) : isBijection σ := by
  dsimp [computeClassSubgroup] at hmem
  refine subgroupClosureLoop_all_bij _ (canonBijectiveGens_all_bij _) _ [[]] ?_ σ hmem
  intro x hx
  cases hx with
  | head => exact isBijection_id
  | tail _ ht => cases ht

private theorem cmpTerm_eq_iff : ∀ (a b : SlottedTerm), cmpTerm a b = .eq ↔ a = b
  | .slot s1, .slot s2 => by
      dsimp [cmpTerm]
      constructor
      · intro h; exact congrArg SlottedTerm.slot ((cmpNat_eq_iff s1 s2).mp h)
      · intro h; injection h with hs; exact (cmpNat_eq_iff s1 s2).mpr hs
  | .const k1, .const k2 => by
      dsimp [cmpTerm]
      constructor
      · intro h; exact congrArg SlottedTerm.const ((cmpNat_eq_iff k1 k2).mp h)
      · intro h; injection h with hk; exact (cmpNat_eq_iff k1 k2).mpr hk
  | .unary op1 a1, .unary op2 a2 => by
      dsimp [cmpTerm]
      cases h : cmpNat op1 op2
      · exact ⟨(fun h0 => by cases h0), (fun h0 => by injection h0 with ho _; rw [(cmpNat_eq_iff op1 op2).mpr ho] at h; cases h)⟩
      · have ho := (cmpNat_eq_iff op1 op2).mp h; subst ho
        constructor
        · intro ha; exact congrArg (SlottedTerm.unary op1) ((cmpTerm_eq_iff a1 a2).mp ha)
        · intro heq; injection heq with _ ha; exact (cmpTerm_eq_iff a1 a2).mpr ha
      · exact ⟨(fun h0 => by cases h0), (fun h0 => by injection h0 with ho _; rw [(cmpNat_eq_iff op1 op2).mpr ho] at h; cases h)⟩
  | .app op1 l1 r1, .app op2 l2 r2 => by
      dsimp [cmpTerm]
      cases h1 : cmpNat op1 op2
      · exact ⟨(fun h0 => by cases h0), (fun h0 => by injection h0 with ho _ _; rw [(cmpNat_eq_iff op1 op2).mpr ho] at h1; cases h1)⟩
      · have ho := (cmpNat_eq_iff op1 op2).mp h1; subst ho
        cases h2 : cmpTerm l1 l2
        · exact ⟨(fun h0 => by cases h0), (fun h0 => by injection h0 with _ hl _; rw [(cmpTerm_eq_iff l1 l2).mpr hl] at h2; cases h2)⟩
        · have hl := (cmpTerm_eq_iff l1 l2).mp h2; subst hl
          constructor
          · intro hr; exact congrArg (SlottedTerm.app op1 l1) ((cmpTerm_eq_iff r1 r2).mp hr)
          · intro heq; injection heq with _ _ hr; exact (cmpTerm_eq_iff r1 r2).mpr hr
        · exact ⟨(fun h0 => by cases h0), (fun h0 => by injection h0 with _ hl _; rw [(cmpTerm_eq_iff l1 l2).mpr hl] at h2; cases h2)⟩
      · exact ⟨(fun h0 => by cases h0), (fun h0 => by injection h0 with ho _ _; rw [(cmpNat_eq_iff op1 op2).mpr ho] at h1; cases h1)⟩
  | .bind b1 body1, .bind b2 body2 => by
      dsimp [cmpTerm]
      cases h : cmpNat b1 b2
      · exact ⟨(fun h0 => by cases h0), (fun h0 => by injection h0 with hb _; rw [(cmpNat_eq_iff b1 b2).mpr hb] at h; cases h)⟩
      · have hb := (cmpNat_eq_iff b1 b2).mp h; subst hb
        constructor
        · intro hbd; exact congrArg (SlottedTerm.bind b1) ((cmpTerm_eq_iff body1 body2).mp hbd)
        · intro heq; injection heq with _ hbd; exact (cmpTerm_eq_iff body1 body2).mpr hbd
      · exact ⟨(fun h0 => by cases h0), (fun h0 => by injection h0 with hb _; rw [(cmpNat_eq_iff b1 b2).mpr hb] at h; cases h)⟩
  | .slot _, .const _ | .slot _, .unary _ _ | .slot _, .app _ _ _ | .slot _, .bind _ _
  | .const _, .slot _ | .const _, .unary _ _ | .const _, .app _ _ _ | .const _, .bind _ _
  | .unary _ _, .slot _ | .unary _ _, .const _ | .unary _ _, .app _ _ _ | .unary _ _, .bind _ _
  | .app _ _ _, .slot _ | .app _ _ _, .const _ | .app _ _ _, .unary _ _ | .app _ _ _, .bind _ _
  | .bind _ _, .slot _ | .bind _ _, .const _ | .bind _ _, .unary _ _ | .bind _ _, .app _ _ _ =>
      ⟨(fun h => by cases h), (fun h => by cases h)⟩

private theorem cmpNat_swap (a b : Nat) : cmpNat b a = (cmpNat a b).swap := by
  dsimp [cmpNat]
  by_cases h1 : a < b
  · rw [ite_pos h1, ite_neg (fun hba => Nat.lt_irrefl a (Nat.lt_trans h1 hba)), ite_pos h1]; rfl
  · rw [ite_neg h1]
    by_cases h2 : b < a
    · rw [ite_pos h2, ite_neg h1, ite_pos h2]; rfl
    · rw [ite_neg h2, ite_neg h2, ite_neg h1]; rfl

private theorem cmpTerm_swap : ∀ (a b : SlottedTerm), cmpTerm b a = (cmpTerm a b).swap
  | .slot s1, .slot s2 => cmpNat_swap s1 s2
  | .const k1, .const k2 => cmpNat_swap k1 k2
  | .unary op1 a1, .unary op2 a2 => by
      dsimp [cmpTerm]
      rw [cmpNat_swap op1 op2]
      cases cmpNat op1 op2
      · rfl
      · exact cmpTerm_swap a1 a2
      · rfl
  | .app op1 l1 r1, .app op2 l2 r2 => by
      dsimp [cmpTerm]
      rw [cmpNat_swap op1 op2]
      cases cmpNat op1 op2
      · rfl
      · rw [cmpTerm_swap l1 l2]
        cases cmpTerm l1 l2
        · rfl
        · exact cmpTerm_swap r1 r2
        · rfl
      · rfl
  | .bind b1 body1, .bind b2 body2 => by
      dsimp [cmpTerm]
      rw [cmpNat_swap b1 b2]
      cases cmpNat b1 b2
      · rfl
      · exact cmpTerm_swap body1 body2
      · rfl
  | .slot _, .const _ | .slot _, .unary _ _ | .slot _, .app _ _ _ | .slot _, .bind _ _
  | .const _, .slot _ | .const _, .unary _ _ | .const _, .app _ _ _ | .const _, .bind _ _
  | .unary _ _, .slot _ | .unary _ _, .const _ | .unary _ _, .app _ _ _ | .unary _ _, .bind _ _
  | .app _ _ _, .slot _ | .app _ _ _, .const _ | .app _ _ _, .unary _ _ | .app _ _ _, .bind _ _
  | .bind _ _, .slot _ | .bind _ _, .const _ | .bind _ _, .unary _ _ | .bind _ _, .app _ _ _ => rfl

private theorem cmpTerm_lt_gt (a b : SlottedTerm) : cmpTerm a b = .lt ↔ cmpTerm b a = .gt := by
  rw [cmpTerm_swap a b]
  cases cmpTerm a b
  · exact ⟨(fun _ => rfl), (fun _ => rfl)⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

private theorem cmpTerm_trans :
    ∀ (a b c : SlottedTerm), cmpTerm a b = .lt → cmpTerm b c = .lt → cmpTerm a c = .lt
  | .slot s1, .slot s2, .slot s3, h1, h2 => cmpNat_trans h1 h2
  | .const k1, .const k2, .const k3, h1, h2 => cmpNat_trans h1 h2
  | .unary op1 a1, .unary op2 a2, .unary op3 a3, h1, h2 => by
      dsimp [cmpTerm] at *
      cases ho1 : cmpNat op1 op2 with
      | lt =>
          cases ho2 : cmpNat op2 op3 with
          | lt => rw [cmpNat_trans ho1 ho2]
          | eq => have he := (cmpNat_eq_iff op2 op3).mp ho2; subst he; rw [ho1]
          | gt => rw [ho2] at h2; cases h2
      | eq =>
          rw [ho1] at h1
          have he1 := (cmpNat_eq_iff op1 op2).mp ho1; subst he1
          cases ho2 : cmpNat op1 op3 with
          | lt => rfl
          | eq =>
              rw [ho2] at h2
              exact cmpTerm_trans a1 a2 a3 h1 h2
          | gt => rw [ho2] at h2; cases h2
      | gt => rw [ho1] at h1; cases h1
  | .app op1 l1 r1, .app op2 l2 r2, .app op3 l3 r3, h1, h2 => by
      dsimp [cmpTerm] at *
      cases ho1 : cmpNat op1 op2 with
      | lt =>
          cases ho2 : cmpNat op2 op3 with
          | lt => rw [cmpNat_trans ho1 ho2]
          | eq => have he := (cmpNat_eq_iff op2 op3).mp ho2; subst he; rw [ho1]
          | gt => rw [ho2] at h2; cases h2
      | eq =>
          rw [ho1] at h1
          have he1 := (cmpNat_eq_iff op1 op2).mp ho1; subst he1
          cases ho2 : cmpNat op1 op3 with
          | lt => rfl
          | eq =>
              rw [ho2] at h2
              cases hl1 : cmpTerm l1 l2 with
              | lt =>
                  cases hl2 : cmpTerm l2 l3 with
                  | lt => rw [cmpTerm_trans l1 l2 l3 hl1 hl2]
                  | eq => have hle := (cmpTerm_eq_iff l2 l3).mp hl2; subst hle; rw [hl1]
                  | gt => rw [hl2] at h2; cases h2
              | eq =>
                  rw [hl1] at h1
                  have hle1 := (cmpTerm_eq_iff l1 l2).mp hl1; subst hle1
                  cases hl2 : cmpTerm l1 l3 with
                  | lt => rfl
                  | eq =>
                      rw [hl2] at h2
                      exact cmpTerm_trans r1 r2 r3 h1 h2
                  | gt => rw [hl2] at h2; cases h2
              | gt => rw [hl1] at h1; cases h1
          | gt => rw [ho2] at h2; cases h2
      | gt => rw [ho1] at h1; cases h1
  | .bind b1 body1, .bind b2 body2, .bind b3 body3, h1, h2 => by
      dsimp [cmpTerm] at *
      cases hb1 : cmpNat b1 b2 with
      | lt =>
          cases hb2 : cmpNat b2 b3 with
          | lt => rw [cmpNat_trans hb1 hb2]
          | eq => have he := (cmpNat_eq_iff b2 b3).mp hb2; subst he; rw [hb1]
          | gt => rw [hb2] at h2; cases h2
      | eq =>
          rw [hb1] at h1
          have he1 := (cmpNat_eq_iff b1 b2).mp hb1; subst he1
          cases hb2 : cmpNat b1 b3 with
          | lt => rfl
          | eq =>
              rw [hb2] at h2
              exact cmpTerm_trans body1 body2 body3 h1 h2
          | gt => rw [hb2] at h2; cases h2
      | gt => rw [hb1] at h1; cases h1
  | .slot _, .slot _, .const _, _, _ | .slot _, .slot _, .unary _ _, _, _ | .slot _, .slot _, .app _ _ _, _, _ | .slot _, .slot _, .bind _ _, _, _
  | .slot _, .const _, .const _, _, _ | .slot _, .const _, .unary _ _, _, _ | .slot _, .const _, .app _ _ _, _, _ | .slot _, .const _, .bind _ _, _, _
  | .slot _, .unary _ _, .unary _ _, _, _ | .slot _, .unary _ _, .app _ _ _, _, _ | .slot _, .unary _ _, .bind _ _, _, _
  | .slot _, .app _ _ _, .app _ _ _, _, _ | .slot _, .app _ _ _, .bind _ _, _, _
  | .slot _, .bind _ _, .bind _ _, _, _
  | .const _, .const _, .unary _ _, _, _ | .const _, .const _, .app _ _ _, _, _ | .const _, .const _, .bind _ _, _, _
  | .const _, .unary _ _, .unary _ _, _, _ | .const _, .unary _ _, .app _ _ _, _, _ | .const _, .unary _ _, .bind _ _, _, _
  | .const _, .app _ _ _, .app _ _ _, _, _ | .const _, .app _ _ _, .bind _ _, _, _
  | .const _, .bind _ _, .bind _ _, _, _
  | .unary _ _, .unary _ _, .app _ _ _, _, _ | .unary _ _, .unary _ _, .bind _ _, _, _
  | .unary _ _, .app _ _ _, .app _ _ _, _, _ | .unary _ _, .app _ _ _, .bind _ _, _, _
  | .unary _ _, .bind _ _, .bind _ _, _, _
  | .app _ _ _, .app _ _ _, .bind _ _, _, _
  | .app _ _ _, .bind _ _, .bind _ _, _, _ => rfl
  | .slot _, .const _, .slot _, _, h2 | .slot _, .unary _ _, .slot _, _, h2 | .slot _, .unary _ _, .const _, _, h2
  | .slot _, .app _ _ _, .slot _, _, h2 | .slot _, .app _ _ _, .const _, _, h2 | .slot _, .app _ _ _, .unary _ _, _, h2
  | .slot _, .bind _ _, .slot _, _, h2 | .slot _, .bind _ _, .const _, _, h2 | .slot _, .bind _ _, .unary _ _, _, h2 | .slot _, .bind _ _, .app _ _ _, _, h2
  | .const _, .unary _ _, .slot _, _, h2 | .const _, .unary _ _, .const _, _, h2
  | .const _, .app _ _ _, .slot _, _, h2 | .const _, .app _ _ _, .const _, _, h2 | .const _, .app _ _ _, .unary _ _, _, h2
  | .const _, .bind _ _, .slot _, _, h2 | .const _, .bind _ _, .const _, _, h2 | .const _, .bind _ _, .unary _ _, _, h2 | .const _, .bind _ _, .app _ _ _, _, h2
  | .unary _ _, .app _ _ _, .slot _, _, h2 | .unary _ _, .app _ _ _, .const _, _, h2 | .unary _ _, .app _ _ _, .unary _ _, _, h2
  | .unary _ _, .bind _ _, .slot _, _, h2 | .unary _ _, .bind _ _, .const _, _, h2 | .unary _ _, .bind _ _, .unary _ _, _, h2 | .unary _ _, .bind _ _, .app _ _ _, _, h2
  | .app _ _ _, .bind _ _, .slot _, _, h2 | .app _ _ _, .bind _ _, .const _, _, h2 | .app _ _ _, .bind _ _, .unary _ _, _, h2 | .app _ _ _, .bind _ _, .app _ _ _, _, h2 =>
      by cases h2
  | .const _, .slot _, _, h1, _ | .unary _ _, .slot _, _, h1, _ | .unary _ _, .const _, _, h1, _
  | .app _ _ _, .slot _, _, h1, _ | .app _ _ _, .const _, _, h1, _ | .app _ _ _, .unary _ _, _, h1, _
  | .bind _ _, .slot _, _, h1, _ | .bind _ _, .const _, _, h1, _ | .bind _ _, .unary _ _, _, h1, _ | .bind _ _, .app _ _ _, _, h1, _ =>
      by cases h1

private theorem termLt_irrefl (a : SlottedTerm) : termLt a a = false := by
  dsimp [termLt]
  rw [(cmpTerm_eq_iff a a).mpr rfl]

private theorem termLt_asym {a b : SlottedTerm} (h : termLt a b = true) : termLt b a = false := by
  dsimp [termLt] at *
  cases hab : cmpTerm a b <;> rw [hab] at h
  · rw [(cmpTerm_lt_gt a b).mp hab]
  · cases h
  · cases h

private theorem termLt_trans {a b c : SlottedTerm}
    (h1 : termLt a b = true) (h2 : termLt b c = true) : termLt a c = true := by
  dsimp [termLt] at *
  cases hab : cmpTerm a b <;> rw [hab] at h1
  · cases hbc : cmpTerm b c <;> rw [hbc] at h2
    · rw [cmpTerm_trans a b c hab hbc]
    · cases h2
    · cases h2
  · cases h1
  · cases h1

private theorem termLt_total (a b : SlottedTerm) :
    termLt a b = true ∨ a = b ∨ termLt b a = true := by
  dsimp [termLt]
  cases h : cmpTerm a b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ((cmpTerm_eq_iff a b).mp h))
  · exact Or.inr (Or.inr (by rw [(cmpTerm_lt_gt b a).mpr h]))

private theorem minTerm_mem_and_le (fb : SlottedTerm) :
    ∀ (x : SlottedTerm) (xs : List SlottedTerm),
      minTerm fb (x :: xs) ∈ x :: xs ∧
      ∀ y, y ∈ x :: xs → termLt y (minTerm fb (x :: xs)) = false
  | x, [] => by
      have hEq : minTerm fb [x] = x := by
        dsimp [minTerm]
        exact bool_ite_false (termLt_irrefl x) x x
      rw [hEq]
      refine ⟨List.Mem.head [], fun y hy => ?_⟩
      cases hy with
      | head => exact termLt_irrefl x
      | tail _ ht => cases ht
  | x, z :: zs => by
      let m := minTerm x (z :: zs)
      let ⟨hmem, hle⟩ := minTerm_mem_and_le x z zs
      have hStep : minTerm fb (x :: z :: zs) = if termLt x m then x else m := rfl
      rw [hStep]
      cases hlt : termLt x m
      · rw [if_false_eq]
        refine ⟨List.Mem.tail x hmem, fun y hy => ?_⟩
        cases hy with
        | head => exact hlt
        | tail _ ht => exact hle y ht
      · rw [if_true_eq]
        refine ⟨List.Mem.head (z :: zs), fun y hy => ?_⟩
        cases hy with
        | head => exact termLt_irrefl x
        | tail _ ht =>
            cases hyl : termLt y x
            · rfl
            · have htrans := termLt_trans hyl hlt
              rw [hle y ht] at htrans
              cases htrans

private theorem minTerm_eq_of_same_nonempty_set (fb1 fb2 : SlottedTerm)
    {x1 x2 : SlottedTerm} {xs1 xs2 : List SlottedTerm}
    (hmem : ∀ y, y ∈ x1 :: xs1 ↔ y ∈ x2 :: xs2) :
    minTerm fb1 (x1 :: xs1) = minTerm fb2 (x2 :: xs2) := by
  let ⟨hm1, hle1⟩ := minTerm_mem_and_le fb1 x1 xs1
  let ⟨hm2, hle2⟩ := minTerm_mem_and_le fb2 x2 xs2
  cases termLt_total (minTerm fb1 (x1 :: xs1)) (minTerm fb2 (x2 :: xs2)) with
  | inl hlt =>
      have hf := hle2 (minTerm fb1 (x1 :: xs1)) ((hmem _).mp hm1)
      rw [hlt] at hf; cases hf
  | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
          have hf := hle1 (minTerm fb2 (x2 :: xs2)) ((hmem _).mpr hm2)
          rw [hgt] at hf; cases hf

/-- Theorem 23 (Headline): Canonical least-orbit representative is invariant under every
    surviving symmetry `π` in the class's active symmetry subgroup. -/
theorem canonOrbit_invariant_under_surviving_sym
    (g : SlottedEGraph) (c : Nat) (π : SlotPerm) (t : SlottedTerm)
    (hSub : IsSubgroup (activeSymmetriesOf g c))
    (hMem : π ∈ activeSymmetriesOf g c) :
    canonOrbit g c (applyPermToTerm π t) = canonOrbit g c t := by
  dsimp [canonOrbit]
  cases hSyms : activeSymmetriesOf g c with
  | nil =>
      rw [hSyms] at hMem
      cases hMem
  | cons s0 srest =>
      rw [hSyms] at hSub hMem
      dsimp [List.map]
      refine minTerm_eq_of_same_nonempty_set _ _ ?_
      intro y
      have h1 : y ∈ (s0 :: srest).map (fun σ => applyPermToTerm σ (applyPermToTerm π t)) ↔
          y ∈ (s0 :: srest).map (fun σ => applyPermToTerm σ t) := by
        constructor
        · intro hm1
          let ⟨σ, hσ, hy⟩ := (mem_map_iff (fun σ => applyPermToTerm σ (applyPermToTerm π t)) y _).mp hm1
          let ⟨ρ, hρ, heq⟩ := hSub.2.2.1 σ π hσ hMem
          apply (mem_map_iff (fun σ => applyPermToTerm σ t) y _).mpr
          refine ⟨ρ, hρ, ?_⟩
          rw [applyPermToTerm_congr heq t, applyPermToTerm_comp σ π t, hy]
        · intro hm2
          let ⟨ρ, hρ, hy⟩ := (mem_map_iff (fun σ => applyPermToTerm σ t) y _).mp hm2
          let ⟨πInv, hπInv, hInvEq⟩ := hSub.2.2.2 π hMem
          let ⟨σ, hσ, hCompEq⟩ := hSub.2.2.1 ρ πInv hρ hπInv
          apply (mem_map_iff (fun σ => applyPermToTerm σ (applyPermToTerm π t)) y _).mpr
          refine ⟨σ, hσ, ?_⟩
          rw [applyPermToTerm_congr hCompEq (applyPermToTerm π t)]
          rw [applyPermToTerm_comp ρ πInv (applyPermToTerm π t)]
          rw [applyPermToTerm_congr hInvEq (applyPermToTerm π t)]
          rw [applyPermToTerm_inv_left (hSub.1 π hMem) t, hy]
      exact h1

/-- Theorem 24: `canonOrbit` is idempotent whenever `activeSymmetriesOf g c` is a subgroup. -/
theorem canonOrbit_idempotent (g : SlottedEGraph) (c : Nat) (t : SlottedTerm)
    (hSub : IsSubgroup (activeSymmetriesOf g c)) :
    canonOrbit g c (canonOrbit g c t) = canonOrbit g c t := by
  cases hSyms : activeSymmetriesOf g c with
  | nil =>
      let ⟨e, he, _⟩ := hSub.2.1
      rw [hSyms] at he
      cases he
  | cons s0 srest =>
      have hmemMin : canonOrbit g c t ∈ (s0 :: srest).map (fun σ => applyPermToTerm σ t) := by
        dsimp [canonOrbit]
        rw [hSyms]
        exact (minTerm_mem_and_le t (applyPermToTerm s0 t)
          (srest.map (fun σ => applyPermToTerm σ t))).1
      let ⟨π, hπ, hEq⟩ := (mem_map_iff (fun σ => applyPermToTerm σ t) (canonOrbit g c t) (s0 :: srest)).mp hmemMin
      have hInv := canonOrbit_invariant_under_surviving_sym g c π t hSub (hSyms ▸ hπ)
      rw [hEq] at hInv
      exact hInv

-- =============================================================================
-- 5. Optimistic Speculative Rollback, Commit, Non-Vacuity & Mutant Disproofs (25..28)
-- =============================================================================

private theorem opsToSpecEdges_spec (ep : Nat) :
    ∀ (ops : List SlotOp) (e : SymEdge),
      e ∈ opsToSpecEdges ep ops → e.epoch = ep ∧ isBijection e.perm
  | [], _, h => by cases h
  | op :: rest, e, h => by
      dsimp [opsToSpecEdges] at h
      cases hb : isBijectionB op.perm
      · rw [hb, if_false_eq] at h
        exact opsToSpecEdges_spec ep rest e h
      · rw [hb, if_true_eq] at h
        cases h with
        | head => exact ⟨rfl, (isBijectionB_iff op.perm).mp hb⟩
        | tail _ ht => exact opsToSpecEdges_spec ep rest e ht

private theorem upsertClassSym_rebuildClassSymsFor (edges : List SymEdge) (c : Nat) :
    ∀ cs : List Nat,
      (∀ (p : List Nat) (a : Nat) (as : List Nat), cs = p ++ a :: as → ∀ z, z ∈ as → a < z) →
      upsertClassSym c (computeClassSubgroup edges c) (rebuildClassSymsFor edges cs) =
        rebuildClassSymsFor edges (insertSortedNat c cs)
  | [], _ => rfl
  | c0 :: rest, hord => by
      dsimp [rebuildClassSymsFor, upsertClassSym, insertSortedNat]
      by_cases hlt : c < c0
      · rw [ite_pos hlt, ite_pos hlt]; rfl
      · rw [ite_neg hlt, ite_neg hlt]
        by_cases heq : c = c0
        · subst heq
          rw [beq_nat_self c, if_true_eq, if_true_eq]; rfl
        · rw [beq_nat_false_of_ne heq, if_false_eq, if_false_eq]
          dsimp [rebuildClassSymsFor]
          have hrest := upsertClassSym_rebuildClassSymsFor edges c rest
            (fun p a as hr => hord (c0 :: p) a as (congrArg (List.cons c0) hr))
          rw [hrest]

private theorem rebuildClassSymsFor_congr_edges (e1 e2 : List SymEdge)
    (cs : List Nat)
    (hEq : ∀ c, c ∈ cs → edgesOfClass e1 c = edgesOfClass e2 c) :
    rebuildClassSymsFor e1 cs = rebuildClassSymsFor e2 cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      dsimp [rebuildClassSymsFor]
      have hsub : computeClassSubgroup e1 c = computeClassSubgroup e2 c := by
        dsimp [computeClassSubgroup]
        rw [hEq c (List.Mem.head rest)]
      rw [hsub, ih (fun x hx => hEq x (List.Mem.tail c hx))]

private theorem edgesOfClass_append (e1 e2 : List SymEdge) (c : Nat) :
    edgesOfClass (e1 ++ e2) c = edgesOfClass e1 c ++ edgesOfClass e2 c := by
  induction e1 with
  | nil => rfl
  | cons x rest ih =>
      dsimp [edgesOfClass]
      cases (x.classId == c)
      · rw [if_false_eq, if_false_eq]; exact ih
      · rw [if_true_eq, if_true_eq]; exact congrArg (List.cons x) ih

private theorem edgesOfClass_empty_of_not_active (edges : List SymEdge) (c : Nat)
    (hnot : c ∉ activeClassIds edges) : edgesOfClass edges c = [] := by
  induction edges with
  | nil => rfl
  | cons x rest ih =>
      dsimp [edgesOfClass]
      have hne : x.classId ≠ c := fun h => hnot ((activeClassIds_mem c (x :: rest)).mpr ⟨x, List.Mem.head rest, h⟩)
      rw [beq_nat_false_of_ne hne, if_false_eq]
      exact ih (fun hm =>
        let ⟨y, hym, hyc⟩ := (activeClassIds_mem c rest).mp hm
        hnot ((activeClassIds_mem c (x :: rest)).mpr ⟨y, List.Mem.tail x hym, hyc⟩))

private theorem upsertAffectedSyms_exact (edges' : List SymEdge) :
    ∀ (todo cs : List Nat),
      (∀ (p : List Nat) (a : Nat) (as : List Nat), cs = p ++ a :: as → ∀ z, z ∈ as → a < z) →
      (∀ c, c ∈ todo → hasAnyEdgeForClass edges' c = true) →
      upsertAffectedSyms edges' todo (rebuildClassSymsFor edges' cs) =
        rebuildClassSymsFor edges' (todo.foldl (fun acc c => insertSortedNat c acc) cs)
  | [], cs, _, _ => rfl
  | c :: rest, cs, hord, hhas => by
      dsimp [upsertAffectedSyms, List.foldl]
      rw [hhas c (List.Mem.head rest), if_true_eq]
      rw [upsertClassSym_rebuildClassSymsFor edges' c cs hord]
      exact upsertAffectedSyms_exact edges' rest (insertSortedNat c cs)
        (insertSortedNat_ordered c cs hord)
        (fun x hx => hhas x (List.Mem.tail c hx))

private theorem foldl_insertSortedNat_ordered :
    ∀ (todo cs : List Nat),
      (∀ (p : List Nat) (a : Nat) (as : List Nat), cs = p ++ a :: as → ∀ z, z ∈ as → a < z) →
      (∀ (p : List Nat) (a : Nat) (as : List Nat),
        todo.foldl (fun acc c => insertSortedNat c acc) cs = p ++ a :: as → ∀ z, z ∈ as → a < z)
  | [], _, hord => hord
  | c :: rest, cs, hord =>
      foldl_insertSortedNat_ordered rest (insertSortedNat c cs) (insertSortedNat_ordered c cs hord)

private theorem foldl_insertSortedNat_mem (z : Nat) :
    ∀ (todo cs : List Nat),
      z ∈ todo.foldl (fun acc c => insertSortedNat c acc) cs ↔ z ∈ todo ∨ z ∈ cs
  | [], cs => ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => by cases h1) (fun h2 => h2)⟩
  | c :: rest, cs => by
      dsimp [List.foldl]
      constructor
      · intro h
        cases (foldl_insertSortedNat_mem z rest (insertSortedNat c cs)).mp h with
        | inl hr => exact Or.inl (List.Mem.tail c hr)
        | inr hc =>
            cases (insertSortedNat_mem c z cs).mp hc with
            | inl heq => subst heq; exact Or.inl (List.Mem.head rest)
            | inr hcs => exact Or.inr hcs
      · intro h
        apply (foldl_insertSortedNat_mem z rest (insertSortedNat c cs)).mpr
        cases h with
        | inl htodo =>
            cases htodo with
            | head => exact Or.inr ((insertSortedNat_mem z z cs).mpr (Or.inl rfl))
            | tail _ ht => exact Or.inl ht
        | inr hcs => exact Or.inr ((insertSortedNat_mem c z cs).mpr (Or.inr hcs))

private theorem applySpeculative_classSyms_eq (g : SlottedEGraph) (ops : List SlotOp)
    (hwf : SlottedWf g) :
    (applySpeculative g ops).classSyms = rebuildClassSyms (applySpeculative g ops).edges := by
  dsimp [applySpeculative, rebuildClassSyms]
  rw [hwf.2.2]
  dsimp [rebuildClassSyms]
  let specEp := g.curEpoch + 1
  let specEdges := opsToSpecEdges specEp ops
  let edges' := g.edges ++ specEdges
  let touched := activeClassIds specEdges
  -- Refresh `g.classSyms` on untouched classes vs touched classes cleanly:
  -- First note that for any `c ∈ activeClassIds g.edges` with `c ∉ touched`,
  -- `edgesOfClass edges' c = edgesOfClass g.edges c`.
  -- For `c ∈ touched`, `upsertAffectedSyms` overwrites `(c, _)` with `computeClassSubgroup edges' c`!
  -- To prove cleanly without assuming `edgesOfClass` agreed on `touched` before overwrite,
  -- prove a direct invariant on `upsertAffectedSyms` over arbitrary initial table `tbl`
  -- agreeing with `rebuildClassSymsFor edges'` on all `c ∉ todo`:
  have hGen : ∀ (todo : List Nat) (cs : List Nat) (tbl : List (Nat × List SlotPerm)),
      (∀ (p : List Nat) (a : Nat) (as : List Nat), cs = p ++ a :: as → ∀ z, z ∈ as → a < z) →
      (∀ c, c ∈ todo → hasAnyEdgeForClass edges' c = true) →
      -- `tbl` has exact keys `cs` and agrees with `computeClassSubgroup edges' c` on `c ∉ todo`
      tbl.map Prod.fst = cs →
      (∀ c syms, (c, syms) ∈ tbl → c ∉ todo → syms = computeClassSubgroup edges' c) →
      upsertAffectedSyms edges' todo tbl =
        rebuildClassSymsFor edges' (todo.foldl (fun acc c => insertSortedNat c acc) cs) := by
    intro todo
    induction todo with
    | nil =>
        intro cs tbl hord0 hhas0 hkeys hagree
        clear hord0 hhas0
        dsimp [upsertAffectedSyms, List.foldl]
        induction tbl generalizing cs with
        | nil =>
            dsimp [List.map] at hkeys
            rw [← hkeys]; rfl
        | cons kv rest ihr =>
            cases kv with
            | mk c syms =>
                dsimp [List.map] at hkeys
                rw [← hkeys]
                dsimp [rebuildClassSymsFor]
                have hseq : syms = computeClassSubgroup edges' c :=
                  hagree c syms (List.Mem.head rest) (fun h => by cases h)
                rw [hseq]
                exact congrArg (List.cons (c, computeClassSubgroup edges' c))
                  (ihr (rest.map Prod.fst) rfl (fun c' s' hm hnot => hagree c' s' (List.Mem.tail _ hm) hnot))
    | cons c rest ih =>
        intro cs tbl hord hhas hkeys hagree
        dsimp [upsertAffectedSyms, List.foldl]
        rw [hhas c (List.Mem.head rest), if_true_eq]
        have hUpKeys : ∀ (tbl0 : List (Nat × List SlotPerm)) (cs0 : List Nat) (v : List SlotPerm),
            tbl0.map Prod.fst = cs0 →
            (upsertClassSym c v tbl0).map Prod.fst = insertSortedNat c cs0 := by
          intro tbl0
          induction tbl0 with
          | nil => intro cs0 _ hk; rw [← hk]; rfl
          | cons kv rest0 ih0 =>
              cases kv with
              | mk c0 s0 =>
                  intro cs0 v hk
                  rw [← hk]
                  dsimp [List.map, upsertClassSym, insertSortedNat]
                  by_cases hlt : c < c0
                  · rw [ite_pos hlt, ite_pos hlt]; rfl
                  · rw [ite_neg hlt, ite_neg hlt]
                    by_cases heq : c = c0
                    · subst heq; rw [beq_nat_self c, if_true_eq, if_true_eq]; rfl
                    · rw [beq_nat_false_of_ne heq, if_false_eq, if_false_eq]
                      dsimp [List.map]
                      exact congrArg (List.cons c0) (ih0 (rest0.map Prod.fst) v rfl)
        have hUpMem : ∀ (tbl0 : List (Nat × List SlotPerm)) (v : List SlotPerm) (c' : Nat) (s' : List SlotPerm),
            (c', s') ∈ upsertClassSym c v tbl0 → (c' = c ∧ s' = v) ∨ (c', s') ∈ tbl0 := by
          intro tbl0 v c' s'
          induction tbl0 with
          | nil =>
              intro hm
              cases hm with
              | head => exact Or.inl ⟨rfl, rfl⟩
              | tail _ ht => cases ht
          | cons kv rest0 ih0 =>
              cases kv with
              | mk c0 s0 =>
                  intro hm
                  dsimp [upsertClassSym] at hm
                  by_cases hlt : c < c0
                  · rw [ite_pos hlt] at hm
                    cases hm with
                    | head => exact Or.inl ⟨rfl, rfl⟩
                    | tail _ ht => exact Or.inr ht
                  · rw [ite_neg hlt] at hm
                    by_cases heq : c = c0
                    · subst heq
                      rw [beq_nat_self c, if_true_eq] at hm
                      cases hm with
                      | head => exact Or.inl ⟨rfl, rfl⟩
                      | tail _ ht => exact Or.inr (List.Mem.tail _ ht)
                    · rw [beq_nat_false_of_ne heq, if_false_eq] at hm
                      cases hm with
                      | head => exact Or.inr (List.Mem.head rest0)
                      | tail _ ht =>
                          cases ih0 ht with
                          | inl h1 => exact Or.inl h1
                          | inr h2 => exact Or.inr (List.Mem.tail _ h2)
        refine ih (insertSortedNat c cs) (upsertClassSym c (computeClassSubgroup edges' c) tbl)
          (insertSortedNat_ordered c cs hord)
          (fun x hx => hhas x (List.Mem.tail c hx))
          (hUpKeys tbl cs _ hkeys) ?_
        intro c' s' hm hnotRest
        cases hUpMem tbl (computeClassSubgroup edges' c) c' s' hm with
        | inl hnew => exact hnew.1.symm ▸ hnew.2
        | inr hold =>
            by_cases hc'c : c' = c
            · -- If `c' = c`, wait: could `(c, old)` still be in `upsertClassSym c v tbl`?
              -- NO! Because `tbl.map Prod.fst = cs` is strictly sorted (no duplicate keys!),
              -- so `upsertClassSym` replaced the unique entry at `c`!
              -- Let's prove directly that `(c, s') ∈ upsertClassSym c v tbl → s' = v` when `cs` is strictly sorted.
              subst hc'c
              have hUniq : ∀ (tbl0 : List (Nat × List SlotPerm)) (cs0 : List Nat) (v : List SlotPerm),
                  tbl0.map Prod.fst = cs0 →
                  (∀ (p : List Nat) (a : Nat) (as : List Nat), cs0 = p ++ a :: as → ∀ z, z ∈ as → a < z) →
                  ∀ s0, (c', s0) ∈ upsertClassSym c' v tbl0 → s0 = v := by
                intro tbl0
                induction tbl0 with
                | nil =>
                    intro _ _ _ _ s0 hm0
                    cases hm0 with | head => rfl | tail _ ht => cases ht
                | cons kv rest0 ih0 =>
                    cases kv with
                    | mk c0 val0 =>
                        intro cs0 v hk0 ho0 s0 hm0
                        rw [← hk0] at ho0
                        dsimp [upsertClassSym] at hm0
                        by_cases hlt : c' < c0
                        · rw [ite_pos hlt] at hm0
                          cases hm0 with
                          | head => rfl
                          | tail _ ht =>
                              cases ht with
                              | head => exact False.elim (Nat.lt_irrefl c' hlt)
                              | tail _ ht2 =>
                                  have hcin : c' ∈ rest0.map Prod.fst :=
                                    (mem_map_iff Prod.fst c' rest0).mpr ⟨(c', s0), ht2, rfl⟩
                                  exact False.elim (Nat.lt_irrefl c' (Nat.lt_trans hlt (ho0 [] c0 _ rfl c' hcin)))
                        · rw [ite_neg hlt] at hm0
                          by_cases heq : c' = c0
                          · subst heq
                            rw [beq_nat_self c', if_true_eq] at hm0
                            cases hm0 with
                            | head => rfl
                            | tail _ ht =>
                                have hcin : c' ∈ rest0.map Prod.fst :=
                                  (mem_map_iff Prod.fst c' rest0).mpr ⟨(c', s0), ht, rfl⟩
                                exact False.elim (Nat.lt_irrefl c' (ho0 [] c' _ rfl c' hcin))
                          · rw [beq_nat_false_of_ne heq, if_false_eq] at hm0
                            cases hm0 with
                            | head => exact False.elim (heq rfl)
                            | tail _ ht =>
                                exact ih0 (rest0.map Prod.fst) v rfl
                                  (fun p a as hr => ho0 (c0 :: p) a as (congrArg (List.cons c0) hr))
                                  s0 ht
              exact hUniq tbl cs (computeClassSubgroup edges' c') hkeys hord s' hm
            · exact hagree c' s' hold (fun hmem =>
                by cases hmem with | head => exact hc'c rfl | tail _ ht => exact hnotRest ht)
  have hMapKeys : ∀ (es : List SymEdge) (cs : List Nat),
      (rebuildClassSymsFor es cs).map Prod.fst = cs := by
    intro es cs
    induction cs with
    | nil => rfl
    | cons x rest ih => exact congrArg (List.cons x) ih
  have hMemReb : ∀ (es : List SymEdge) (cs : List Nat) (c : Nat) (s : List SlotPerm),
      (c, s) ∈ rebuildClassSymsFor es cs → s = computeClassSubgroup es c := by
    intro es cs c s
    induction cs with
    | nil => intro h; cases h
    | cons x rest ih =>
        intro h
        cases h with
        | head => rfl
        | tail _ ht => exact ih ht
  rw [hGen touched (activeClassIds g.edges) (rebuildClassSymsFor g.edges (activeClassIds g.edges))
    (activeClassIds_ordered g.edges)
    (fun c hc => by
      let ⟨e, hem, hec⟩ := (activeClassIds_mem c specEdges).mp hc
      exact (hasAnyEdgeForClass_iff c edges').mpr ⟨e, (mem_append_iff e _ _).mpr (Or.inr hem), hec⟩)
    (hMapKeys g.edges (activeClassIds g.edges))
    (fun c s hm hnotT => by
      have hs := hMemReb g.edges (activeClassIds g.edges) c s hm
      rw [hs]
      dsimp [computeClassSubgroup]
      have hnil := edgesOfClass_empty_of_not_active specEdges c hnotT
      rw [edgesOfClass_append, hnil]
      have hNilApp : ∀ l : List SymEdge, l ++ [] = l := by
        intro l; induction l with | nil => rfl | cons a r i => exact congrArg (List.cons a) i
      rw [hNilApp])]
  have hord1 := foldl_insertSortedNat_ordered touched (activeClassIds g.edges) (activeClassIds_ordered g.edges)
  have hord2 := activeClassIds_ordered edges'
  have hlistEq : touched.foldl (fun acc c => insertSortedNat c acc) (activeClassIds g.edges) = activeClassIds edges' := by
    refine sorted_lt_eq_of_mem_iff _ _ (fun x xs hx => hord1 [] x xs hx) hord1 hord2 ?_
    intro c
    constructor
    · intro h
      apply (activeClassIds_mem c edges').mpr
      cases (foldl_insertSortedNat_mem c touched (activeClassIds g.edges)).mp h with
      | inl h1 =>
          let ⟨e, hm, hc⟩ := (activeClassIds_mem c specEdges).mp h1
          exact ⟨e, (mem_append_iff e _ _).mpr (Or.inr hm), hc⟩
      | inr h2 =>
          let ⟨e, hm, hc⟩ := (activeClassIds_mem c g.edges).mp h2
          exact ⟨e, (mem_append_iff e _ _).mpr (Or.inl hm), hc⟩
    · intro h
      let ⟨e, hm, hc⟩ := (activeClassIds_mem c edges').mp h
      apply (foldl_insertSortedNat_mem c touched (activeClassIds g.edges)).mpr
      cases (mem_append_iff e _ _).mp hm with
      | inl h1 => exact Or.inr ((activeClassIds_mem c g.edges).mpr ⟨e, h1, hc⟩)
      | inr h2 => exact Or.inl ((activeClassIds_mem c specEdges).mpr ⟨e, h2, hc⟩)
  rw [hlistEq]

private theorem filterEdgesLeEpoch_append (baseEp : Nat) (e1 e2 : List SymEdge) :
    filterEdgesLeEpoch baseEp (e1 ++ e2) =
      filterEdgesLeEpoch baseEp e1 ++ filterEdgesLeEpoch baseEp e2 := by
  induction e1 with
  | nil => rfl
  | cons x rest ih =>
      dsimp [filterEdgesLeEpoch]
      by_cases h : x.epoch ≤ baseEp
      · rw [ite_pos h, ite_pos h]; exact congrArg (List.cons x) ih
      · rw [ite_neg h, ite_neg h]; exact ih

private theorem filterEdgesLeEpoch_all_le (baseEp : Nat) :
    ∀ es : List SymEdge, (∀ e, e ∈ es → e.epoch ≤ baseEp) → filterEdgesLeEpoch baseEp es = es
  | [], _ => rfl
  | x :: rest, h => by
      dsimp [filterEdgesLeEpoch]
      rw [ite_pos (h x (List.Mem.head rest))]
      exact congrArg (List.cons x) (filterEdgesLeEpoch_all_le baseEp rest (fun e he => h e (List.Mem.tail x he)))

private theorem filterEdgesLeEpoch_all_gt (baseEp : Nat) :
    ∀ es : List SymEdge, (∀ e, e ∈ es → ¬ (e.epoch ≤ baseEp)) → filterEdgesLeEpoch baseEp es = []
  | [], _ => rfl
  | x :: rest, h => by
      dsimp [filterEdgesLeEpoch]
      rw [ite_neg (h x (List.Mem.head rest))]
      exact filterEdgesLeEpoch_all_gt baseEp rest (fun e he => h e (List.Mem.tail x he))

private theorem affectedClassesAboveEpoch_mem (baseEp c : Nat) :
    ∀ es : List SymEdge,
      c ∈ affectedClassesAboveEpoch baseEp es ↔ ∃ e, e ∈ es ∧ ¬ (e.epoch ≤ baseEp) ∧ e.classId = c
  | [] => ⟨(fun h => by cases h), (fun ⟨_, hm, _, _⟩ => by cases hm)⟩
  | x :: rest => by
      dsimp [affectedClassesAboveEpoch]
      by_cases h : x.epoch ≤ baseEp
      · rw [ite_pos h]
        constructor
        · intro hr
          let ⟨e, hm, hgt, hc⟩ := (affectedClassesAboveEpoch_mem baseEp c rest).mp hr
          exact ⟨e, List.Mem.tail x hm, hgt, hc⟩
        · intro ⟨e, hm, hgt, hc⟩
          cases hm with
          | head => exact False.elim (hgt h)
          | tail _ ht => exact (affectedClassesAboveEpoch_mem baseEp c rest).mpr ⟨e, ht, hgt, hc⟩
      · rw [ite_neg h]
        constructor
        · intro hm
          cases (insertSortedNat_mem x.classId c _).mp hm with
          | inl hcx => exact ⟨x, List.Mem.head rest, h, hcx.symm⟩
          | inr hr =>
              let ⟨e, hme, hgt, hc⟩ := (affectedClassesAboveEpoch_mem baseEp c rest).mp hr
              exact ⟨e, List.Mem.tail x hme, hgt, hc⟩
        · intro ⟨e, hm, hgt, hc⟩
          apply (insertSortedNat_mem x.classId c _).mpr
          cases hm with
          | head => exact Or.inl hc.symm
          | tail _ ht => exact Or.inr ((affectedClassesAboveEpoch_mem baseEp c rest).mpr ⟨e, ht, hgt, hc⟩)

/-- Theorem 25 (Headline): Optimistic speculative insertion followed by incremental DRed
    rollback restores the exact base `SlottedEGraph` (`rollbackSlotted (applySpeculative g ops) = g`). -/
theorem optimistic_slot_rollback_exact (g : SlottedEGraph) (ops : List SlotOp)
    (hwf : SlottedWf g) (hClean : g.curEpoch = g.baseEpoch) :
    rollbackSlotted (applySpeculative g ops) = g := by
  have hSpecSyms := applySpeculative_classSyms_eq g ops hwf
  dsimp [rollbackSlotted]
  have hSpecEp : (applySpeculative g ops).curEpoch = g.baseEpoch + 1 := by
    dsimp [applySpeculative]; rw [hClean]
  have hNotLe : ¬ ((applySpeculative g ops).curEpoch ≤ (applySpeculative g ops).baseEpoch) := by
    rw [hSpecEp]
    dsimp [applySpeculative]
    exact Nat.not_succ_le_self g.baseEpoch
  rw [ite_neg hNotLe]
  have hBaseLe : ∀ e, e ∈ g.edges → e.epoch ≤ g.baseEpoch := fun e he => hClean ▸ (hwf.2.1 e he).1
  let specEdges := opsToSpecEdges (g.curEpoch + 1) ops
  have hSpecGt : ∀ e, e ∈ specEdges → ¬ (e.epoch ≤ g.baseEpoch) := by
    intro e he
    have hep := (opsToSpecEdges_spec (g.curEpoch + 1) ops e he).1
    rw [hep, hClean]
    exact Nat.not_succ_le_self g.baseEpoch
  have hEdgesBase : filterEdgesLeEpoch g.baseEpoch (g.edges ++ specEdges) = g.edges := by
    rw [filterEdgesLeEpoch_append, filterEdgesLeEpoch_all_le g.baseEpoch g.edges hBaseLe,
        filterEdgesLeEpoch_all_gt g.baseEpoch specEdges hSpecGt]
    have hNilApp : ∀ l : List SymEdge, l ++ [] = l := by
      intro l; induction l with | nil => rfl | cons a r i => exact congrArg (List.cons a) i
    exact hNilApp g.edges
  have hSymsEq :
      incrementalUpdateSyms (filterEdgesLeEpoch g.baseEpoch (g.edges ++ specEdges))
        (affectedClassesAboveEpoch g.baseEpoch (g.edges ++ specEdges))
        (applySpeculative g ops).classSyms = g.classSyms := by
    rw [hSpecSyms, hEdgesBase, hwf.2.2]
    dsimp [applySpeculative, rebuildClassSyms]
    let edges' := g.edges ++ specEdges
    let aff := affectedClassesAboveEpoch g.baseEpoch edges'
    have hUnaff : ∀ c, c ∉ aff → edgesOfClass g.edges c = edgesOfClass edges' c := by
      intro c hnot
      have hnotSpec : c ∉ activeClassIds specEdges := by
        intro hin
        let ⟨e, hem, hec⟩ := (activeClassIds_mem c specEdges).mp hin
        exact hnot ((affectedClassesAboveEpoch_mem g.baseEpoch c edges').mpr
          ⟨e, (mem_append_iff e _ _).mpr (Or.inr hem), hSpecGt e hem, hec⟩)
      rw [edgesOfClass_append, edgesOfClass_empty_of_not_active specEdges c hnotSpec]
      have hNilApp : ∀ l : List SymEdge, l ++ [] = l := by
        intro l; induction l with | nil => rfl | cons a r i => exact congrArg (List.cons a) i
      exact (hNilApp _).symm
    have hUnaffKeep : ∀ c, c ∈ activeClassIds edges' → c ∉ aff → hasAnyEdgeForClass g.edges c = true := by
      intro c hcin hnot
      let ⟨e, hem, hec⟩ := (activeClassIds_mem c edges').mp hcin
      cases (mem_append_iff e _ _).mp hem with
      | inl hbase => exact (hasAnyEdgeForClass_iff c g.edges).mpr ⟨e, hbase, hec⟩
      | inr hsp =>
          exact False.elim (hnot ((affectedClassesAboveEpoch_mem g.baseEpoch c edges').mpr
            ⟨e, (mem_append_iff e _ _).mpr (Or.inr hsp), hSpecGt e hsp, hec⟩))
    rw [incrementalUpdateSyms_rebuildClassSymsFor edges' g.edges aff hUnaff hUnaffKeep
      (activeClassIds edges') (fun _ h => h)]
    have hord1 := filter_ordered_preserve (hasAnyEdgeForClass g.edges) (activeClassIds edges')
      (activeClassIds_ordered edges')
    have hord2 := activeClassIds_ordered g.edges
    have hlistEq : (activeClassIds edges').filter (hasAnyEdgeForClass g.edges) = activeClassIds g.edges := by
      refine sorted_lt_eq_of_mem_iff _ _ (fun x xs hx => hord1 [] x xs hx) hord1 hord2 ?_
      intro c
      constructor
      · intro h
        have h2 := ((mem_list_filter_iff (hasAnyEdgeForClass g.edges) c _).mp h).2
        exact (activeClassIds_mem c g.edges).mpr ((hasAnyEdgeForClass_iff c g.edges).mp h2)
      · intro h
        let ⟨e, hem, hec⟩ := (activeClassIds_mem c g.edges).mp h
        exact (mem_list_filter_iff (hasAnyEdgeForClass g.edges) c _).mpr
          ⟨(activeClassIds_mem c edges').mpr ⟨e, (mem_append_iff e _ _).mpr (Or.inl hem), hec⟩,
           (hasAnyEdgeForClass_iff c g.edges).mpr ⟨e, hem, hec⟩⟩
    rw [hlistEq]
  cases g with
  | mk bEp cEp es syms =>
      dsimp at hClean hEdgesBase hSymsEq
      subst hClean
      dsimp [applySpeculative] at hSymsEq ⊢
      rw [hEdgesBase] at hSymsEq
      rw [hEdgesBase, hSymsEq]

/-- Theorem 26: Committing a speculative epoch preserves `SlottedWf`. -/
theorem optimistic_slot_commit_preserves_wf (g : SlottedEGraph) (ops : List SlotOp)
    (hwf : SlottedWf g) : SlottedWf (commitSpeculative (applySpeculative g ops)) := by
  have hSpecSyms := applySpeculative_classSyms_eq g ops hwf
  refine ⟨Nat.le_refl _, ?_, hSpecSyms⟩
  intro e he
  dsimp [commitSpeculative, applySpeculative] at he ⊢
  cases (mem_append_iff e _ _).mp he with
  | inl hbase =>
      let ⟨hep, hbij⟩ := hwf.2.1 e hbase
      exact ⟨Nat.le_trans hep (Nat.le_succ g.curEpoch), hbij⟩
  | inr hspec =>
      let ⟨hep, hbij⟩ := opsToSpecEdges_spec (g.curEpoch + 1) ops e hspec
      exact ⟨hep ▸ Nat.le_refl _, hbij⟩

/-- Theorem 27 (Headline): Constructive non-vacuity witness certifying that `SlottedWf`,
    subgroup closure, strict DRed retraction, canonical orbit collapse, capture-avoiding
    alpha-renaming, and speculative rollback are simultaneously inhabited and non-trivial. -/
theorem slotted_non_vacuity_witness :
    SlottedWf witnessGraph ∧
    (activeSymmetriesOf witnessGraph 1).length = 6 ∧
    (activeSymmetriesOf (dredDeleteSlotEdge witnessGraph 11) 1).length = 2 ∧
    activeSymmetriesOf (dredDeleteSlotEdge witnessGraph 11) 2 = activeSymmetriesOf witnessGraph 2 ∧
    canonOrbit witnessGraph 2 witnessOrbitTerm = .app 5 (.slot 0) (.slot 1) ∧
    effSupport (renameSlot witnessCaptureTerm 0 1) = [1] ∧
    rollbackSlotted (applySpeculative witnessGraph witnessSpecOps) = witnessGraph := by
  have hwf : SlottedWf witnessGraph := by
    refine ⟨Nat.le_refl 0, ?_, rfl⟩
    intro e he
    cases he with
    | head => exact ⟨Nat.le_refl 0, (isBijectionB_iff permSwap01).mp (by decide)⟩
    | tail _ ht1 =>
        cases ht1 with
        | head => exact ⟨Nat.le_refl 0, (isBijectionB_iff permSwap12).mp (by decide)⟩
        | tail _ ht2 =>
            cases ht2 with
            | head => exact ⟨Nat.le_refl 0, (isBijectionB_iff permSwap01).mp (by decide)⟩
            | tail _ ht3 => cases ht3
  refine ⟨hwf, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact optimistic_slot_rollback_exact witnessGraph witnessSpecOps hwf rfl

/-- Theorem 28: Constructive Lean disproof witnessing that all 4 BugInjection mutants
    (M01 stale symmetry after delete, M02 non-canonical orbit, M03 alpha-capture,
    M04 ghost symmetry surviving rollback) violate their respective specifications. -/
theorem slotted_disproof_mutants_m01_to_m04 :
    activeSymmetries (dredDeleteSlotEdgeMutantM01 witnessGraph 11) ≠
      activeSymmetries (rebuildSlotted (removeEdge witnessGraph 11)) ∧
    canonOrbitMutantM02 witnessGraph 2 (applyPermToTerm permSwap01 witnessOrbitTerm) ≠
      canonOrbitMutantM02 witnessGraph 2 witnessOrbitTerm ∧
    effSupport (renameSlotMutantM03 witnessCaptureTerm 0 1) ≠
      replaceSlot (effSupport witnessCaptureTerm) 0 1 ∧
    rollbackSlottedMutantM04 (applySpeculative witnessGraph witnessSpecOps) ≠ witnessGraph := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end SlottedDRed
