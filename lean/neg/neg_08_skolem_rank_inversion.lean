/-
  neg_08_skolem_rank_inversion.lean — Failing Negative Control #8 (Theorem T1 + T5 / CE-Skolem).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: models a 3-item Skolem congruence cycle (`0 = cong`, `1 = eq_s`, `2 = t_s`)
  where omitting `termRank(t_s)` assigns inverted ranks `rank 0 = 1`, `rank 1 = 2`, `rank 2 = 3`,
  so `cong` depends on `t_s` with `rank 2 = 3` NOT `< rank 0 = 1`, violating `RankSupported`.
-/
import DecrementalEgglog

open DecrementalEgglog

namespace Neg08SkolemRankInversion

-- 0 = cong(t_s, f(b)) depends on [2] (t_s);
-- 1 = eq_s depends on [0] (cong);
-- 2 = t_s (Skolem term) depends on [1] (eq_s).
def SkolemCycleRule : List Nat → Nat → Prop
  | [2], 0 => True
  | [0], 1 => True
  | [1], 2 => True
  | _, _ => False

def invertedRank : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ => 0

theorem skolem_rank_inversion_must_fail :
    RankSupported (fun _ => False) SkolemCycleRule (fun x => x < 3) invertedRank := by
  intro x hx
  match x with
  | 0 =>
      exact Or.inr ⟨[2], trivial, fun w hw => by
        cases hw with
        | head => exact ⟨by decide, by decide⟩
        | tail _ h => cases h⟩
  | 1 =>
      exact Or.inr ⟨[0], trivial, fun w hw => by
        cases hw with
        | head => exact ⟨by decide, by decide⟩
        | tail _ h => cases h⟩
  | 2 =>
      exact Or.inr ⟨[1], trivial, fun w hw => by
        cases hw with
        | head => exact ⟨by decide, by decide⟩
        | tail _ h => cases h⟩
  | n + 3 =>
      exact False.elim (by cases hx)

end Neg08SkolemRankInversion
