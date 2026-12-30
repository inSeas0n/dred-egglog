/-
  neg_16_stale_domination_after_delete.lean — Failing Negative Control #16
  (v1.5.0 Layer-2 Extractor Mutant M3: Stale Domination Flag After Cheap Witness Delete).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: attempts to certify that `mutantStaleDominationFilter domPreBest domPostGraph`
  (which keeps pre-retraction domination pruning active after deleting cheap witness `0 <- []`)
  retains a surviving witness for root class `0`.
  Fails in the Lean 4 kernel because fallback edge `⟨1, 0, [1], 1⟩` is falsely suppressed.
-/
import Spec.EclearSpec
import Spec.IncrementalEclearSpec
import IncrementalEclearProofs

open Spec.EclearSpec
open Spec.IncrementalEclearSpec

namespace Neg16StaleDominationAfterDelete

theorem mutant_stale_domination_after_delete_must_fail :
    ∃ e, e ∈ mutantStaleDominationFilter domPreBest domPostGraph ∧ e.head = 0 := by
  exact ⟨⟨1, 0, [1], 1⟩, by decide, rfl⟩

end Neg16StaleDominationAfterDelete
