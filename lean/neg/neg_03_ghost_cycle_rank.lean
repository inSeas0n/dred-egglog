/-
  neg_03_ghost_cycle_rank.lean — Failing Negative Control #3 (Theorem T1).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: attempts to prove `RankSupported` for a 2-item mutual ghost cycle
  (`true` supported by `false`, `false` supported by `true`) with equal ranks `rank _ = 1`,
  violating strict well-founded rank decrease (`rank w < rank x`).
-/
import DecrementalEgglog

open DecrementalEgglog

namespace Neg03GhostCycleRank

def CycleRule : List Bool → Bool → Prop
  | [false], true => True
  | [true], false => True
  | _, _ => False

theorem ghost_cycle_rank_must_fail :
    RankSupported (fun _ => False) CycleRule (fun _ => True) (fun _ => 1) := by
  intro x _
  cases x with
  | true =>
      exact Or.inr ⟨[false], trivial, fun w hw => ⟨trivial, Nat.le_refl 1⟩⟩
  | false =>
      exact Or.inr ⟨[true], trivial, fun w hw => ⟨trivial, Nat.le_refl 1⟩⟩

end Neg03GhostCycleRank
