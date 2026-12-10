/-
  neg_ghost_cycle_rank.lean — Paired Failing Negative Control for Theorem T1.
  MUST FAIL Lean 4 typechecking with non-zero exit code!

  Fault injected: attempts to satisfy `RankSupported` on a 2-item mutual ghost cycle
  (`true` supported by `false`, `false` supported by `true`) with equal ranks `rank _ = 1`,
  violating strict well-founded rank decrease (`rank w < rank x`).
-/

namespace NegGhostCycleRank

def RankSupported {α : Type} (Base : α → Prop) (Rule : List α → α → Prop)
    (S1 : α → Prop) (rank : α → Nat) : Prop :=
  ∀ x, S1 x →
    Base x ∨
    ∃ ws : List α, Rule ws x ∧ ∀ w, w ∈ ws → S1 w ∧ rank w < rank x

def CycleRule : List Bool → Bool → Prop
  | [false], true => True
  | [true], false => True
  | _, _ => False

-- Deliberately false claim: equal-rank 2-cycle cannot satisfy strict `<` rank decrease!
theorem ghost_cycle_rank_must_fail :
    RankSupported (fun _ => False) CycleRule (fun _ => True) (fun _ => 1) := by
  intro x _
  cases x with
  | true =>
      exact Or.inr ⟨[false], trivial, fun w hw => ⟨trivial, Nat.le_refl 1⟩⟩
  | false =>
      exact Or.inr ⟨[true], trivial, fun w hw => ⟨trivial, Nat.le_refl 1⟩⟩

end NegGhostCycleRank
