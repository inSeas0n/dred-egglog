/-
  neg_09_eclear_keep_self_loop.lean — Failing Negative Control #9 (Eclear M1 Self-Loop Leak).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: models BugInjection Mutant M1 (`eclearPruneMutantM1`), which skips the
  explicit `noSelfLoop` check, and attempts to certify `eclear_eliminates_self_loops`
  (`∀ e ∈ eclearPruneMutantM1 0 mutantM1Graph, e.head ∉ e.children`).
  Fails in the Lean 4 kernel because self-loop `⟨1, 0, [0], 1⟩` survives `eclearPruneMutantM1`.
-/
import Spec.EclearSpec
import EclearProofs

open Spec.EclearSpec

namespace Neg09EclearKeepSelfLoop

theorem mutant_m1_self_loop_elimination_must_fail :
    ∀ e, e ∈ eclearPruneMutantM1 0 mutantM1Graph → e.head ∉ e.children := by
  intro e he hSelf
  have hFalse : False := by
    have hEq : eclearPruneMutantM1 0 mutantM1Graph = [⟨0, 0, [], 1⟩] := by decide
    rw [hEq] at he
    cases he with
    | head => cases hSelf
    | tail _ ht => cases ht
  exact hFalse

end Neg09EclearKeepSelfLoop
