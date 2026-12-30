/-
  neg_15_missed_revival_after_insert.lean — Failing Negative Control #15
  (v1.5.0 Dynamic Eclear Mutant M2: Missed Revival After Edge Insertion).
  MUST FAIL Lean 4.37.0 kernel elaboration with `proved that the proposition ... is false`!

  Fault injected: attempts to prove by ground kernel evaluation that edge `⟨0, 0, [1], 1⟩`
  survives `mutantMissedRevivalAfterInsert` after inserting leaf `⟨2, 2, [], 1⟩`.
  Refuted directly in the Lean 4 kernel because monotone shrink fails to revive edges 0 and 1.
-/
import Spec.EclearSpec
import Spec.IncrementalEclearSpec
import IncrementalEclearProofs

open Spec.EclearSpec
open Spec.IncrementalEclearSpec

namespace Neg15MissedRevivalAfterInsert

theorem mutant_missed_revival_after_insert_must_fail :
    ⟨0, 0, [1], 1⟩ ∈
      mutantMissedRevivalAfterInsert 0 insertRevivalPreGraph insertRevivalAdded := by
  decide

end Neg15MissedRevivalAfterInsert
