/-
  neg_08_unretracted_speculative_ghost.lean — Failing Negative Control (Optimistic Rollback).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: models a broken rollback that leaves epoch-1 speculative edge `(b, c, tag=1)`
  unretracted as a surviving ghost equivalence (`a ~ c`), and attempts to prove that the
  unretracted speculative state `buggyGhostSet` satisfies `RankSupported` over the retracted
  graph `retractEpoch witnessSpecGraph 1` (equivalently, preserves base equivalence).
  Base pairs `(a, b)` succeed cleanly; ONLY the unretracted speculative ghost `(b, c)` fails
  because `retractEpoch witnessSpecGraph 1` requires `1 ≠ 1` (contradiction).
-/
import OptimisticRollback

open DecrementalEgglog
open OptimisticRollback

namespace Neg08UnretractedSpeculativeGhost

/-- Buggy surviving set after rollback that fails to erase speculative ghost `(b, c)`. -/
def buggyGhostSet (p : WitnessTerm × WitnessTerm) : Prop :=
  witnessRollbackSet p ∨ (p.1 = .b ∧ p.2 = .c)

theorem unretracted_speculative_ghost_must_fail :
    RankSupported (EqBase (retractEpoch witnessSpecGraph 1)) (EqRule witnessRule)
      buggyGhostSet witnessRollbackRank := by
  intro p hp
  cases hp with
  | inl hBase =>
      cases witnessRollback_rankSupported p hBase with
      | inl hEqB => exact Or.inl hEqB
      | inr hStep =>
          rcases hStep with ⟨ws, hR, hP⟩
          exact Or.inr ⟨ws, hR, fun w hw => ⟨Or.inl (hP w hw).1, (hP w hw).2⟩⟩
  | inr hGhost =>
      rcases hGhost with ⟨hB, hC⟩
      cases p with
      | mk u v =>
          dsimp at hB hC
          subst hB
          subst hC
          -- Fault: tries to justify speculative ghost `(b, c)` with retracted epoch tag `1`,
          -- violating `(retractEpoch witnessSpecGraph 1).edge .b .c 1` (`1 ≠ 1`)!
          exact Or.inl (Or.inr ⟨1, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, by decide⟩)

end Neg08UnretractedSpeculativeGhost
