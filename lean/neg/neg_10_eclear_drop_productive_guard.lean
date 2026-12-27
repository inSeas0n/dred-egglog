/-
  neg_10_eclear_drop_productive_guard.lean — Failing Negative Control #10 (Eclear M2 Productive Guard Drop).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: models BugInjection Mutant M2 (`eclearPruneMutantM2`), which skips the
  bottom-up productive fixed-point guard, and attempts to certify that every surviving edge
  in `eclearPruneMutantM2 0 mutantM2Graph` has a productive head (`ProductiveClass`).
  Fails in the Lean 4 kernel because `mutantM2Graph` is a pure cycle with zero leaves.
-/
import Spec.EclearSpec
import EclearProofs

open Spec.EclearSpec

namespace Neg10EclearDropProductiveGuard

theorem mutant_m2_productive_survival_must_fail :
    ∀ e, e ∈ eclearPruneMutantM2 0 mutantM2Graph →
      ProductiveClass (eclearPruneMutantM2 0 mutantM2Graph) e.head := by
  intro e he
  have hEmpty : eclearPruneMutantM2 0 mutantM2Graph = [] := by decide
  rw [hEmpty] at he
  cases he

end Neg10EclearDropProductiveGuard
