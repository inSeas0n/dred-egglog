/-
  neg_11_eclear_skip_root_context.lean — Failing Negative Control #11 (Eclear M3 Root-Context Skip).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: models BugInjection Mutant M3 (`eclearPruneMutantM3`), which skips the
  root-context removable-cycle (`removeHeads`) filter, and attempts to certify that no
  surviving edge references `root = 0` as a child (`0 ∉ e.children`).
  Fails in the Lean 4 kernel because back-edge `⟨3, 1, [0], 1⟩` survives `eclearPruneMutantM3`.
-/
import Spec.EclearSpec
import EclearProofs

open Spec.EclearSpec

namespace Neg11EclearSkipRootContext

theorem mutant_m3_root_back_edge_elimination_must_fail :
    ∀ e, e ∈ eclearPruneMutantM3 0 mutantM3Graph → 0 ∉ e.children := by
  intro e he hRoot
  have hPruned : eclearPruneMutantM3 0 mutantM3Graph =
      [⟨0, 0, [], 2⟩, ⟨1, 0, [1], 1⟩, ⟨2, 1, [], 1⟩] := by decide
  rw [hPruned] at he
  cases he with
  | head => cases hRoot
  | tail _ ht1 =>
      cases ht1 with
      | head =>
          cases hRoot with
          | tail _ ht => cases ht
      | tail _ ht2 =>
          cases ht2 with
          | head => cases hRoot
          | tail _ ht3 => cases ht3

end Neg11EclearSkipRootContext
