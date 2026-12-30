/-
  neg_15_missed_revival_after_insert.lean — Failing Negative Control #15
  (v1.5.0 Dynamic Eclear Mutant M2: Missed Revival After Edge Insertion).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: attempts to prove `EdgesEquiv` between `mutantMissedRevivalAfterInsert`
  (which applies monotone shrink `eclearPrune 0 Gpre ++ Gadded` on an edge insertion
  without reviving previously non-productive edges) and exact `eclearPrune 0 (Gpre ++ Gadded)`.
  Fails in the Lean 4 kernel because inserting leaf `⟨2, 2, [], 1⟩` revives edges 0 and 1.
-/
import Spec.EclearSpec
import Spec.IncrementalEclearSpec
import IncrementalEclearProofs

open Spec.EclearSpec
open Spec.IncrementalEclearSpec

namespace Neg15MissedRevivalAfterInsert

theorem mutant_missed_revival_after_insert_must_fail :
    EdgesEquiv (mutantMissedRevivalAfterInsert 0 insertRevivalPreGraph insertRevivalAdded)
      (eclearPrune 0 (insertRevivalPreGraph ++ insertRevivalAdded)) := by
  intro e
  constructor <;> (intro h; decide)

end Neg15MissedRevivalAfterInsert
