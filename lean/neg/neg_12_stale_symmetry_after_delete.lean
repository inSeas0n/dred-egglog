/-
  neg_12_stale_symmetry_after_delete.lean — Failing Negative Control #12
  (Slotted DRed M01 Stale Symmetry After Edge Deletion).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: models BugInjection Mutant M01 (`dredDeleteSlotEdgeMutantM01`),
  which deletes edge `11` from `witnessGraph.edges` while skipping incremental
  retraction of affected symmetry subgroups in `classSyms`, and attempts to certify
  that `activeSymmetries (dredDeleteSlotEdgeMutantM01 witnessGraph 11)` equals
  `activeSymmetries (rebuildSlotted (removeEdge witnessGraph 11))`.
  Fails closed in the Lean 4.37.0 kernel because class `1` retains stale `S_3` (6
  permutations) instead of retracting to `Z_2` (2 permutations).
-/
import Spec.SlottedDRedSpec
import SlottedDRed

open Spec.SlottedDRedSpec

namespace Neg12StaleSymmetryAfterDelete

theorem mutant_m01_stale_symmetry_matches_rebuild_must_fail :
    activeSymmetries (dredDeleteSlotEdgeMutantM01 witnessGraph 11) =
      activeSymmetries (rebuildSlotted (removeEdge witnessGraph 11)) := by
  decide

end Neg12StaleSymmetryAfterDelete
