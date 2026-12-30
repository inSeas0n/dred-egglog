/-
  neg_14_stale_self_loop_after_split.lean — Failing Negative Control #14
  (v1.5.0 Dynamic Eclear Mutant M1: Stale Self-Loop Cache After DRed Split).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: attempts to prove `EdgesEquiv` between `mutantStaleSelfLoopAfterSplit`
  (which retains pre-split self-loop IDs after a DRed class split un-loops edge 2)
  and exact `eclearPrune 0 splitUnloopPostGraph`.
  Fails in the Lean 4 kernel because edge `⟨2, 2, [1], 1⟩` survives exact Eclear but
  is dropped by the stale self-loop cache.
-/
import Spec.EclearSpec
import Spec.IncrementalEclearSpec
import IncrementalEclearProofs

open Spec.EclearSpec
open Spec.IncrementalEclearSpec

namespace Neg14StaleSelfLoopAfterSplit

theorem mutant_stale_self_loop_after_split_must_fail :
    EdgesEquiv (mutantStaleSelfLoopAfterSplit 0 splitUnloopPreGraph splitUnloopPostGraph)
      (eclearPrune 0 splitUnloopPostGraph) := by
  intro e
  constructor <;> (intro h; decide)

end Neg14StaleSelfLoopAfterSplit
