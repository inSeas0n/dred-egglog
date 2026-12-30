/-
  neg_14_stale_self_loop_after_split.lean — Failing Negative Control #14
  (v1.5.0 Dynamic Eclear Mutant M1: Stale Self-Loop Cache After DRed Split).
  MUST FAIL Lean 4.37.0 kernel elaboration with `proved that the proposition ... is false`!

  Fault injected: attempts to prove by ground kernel evaluation that the un-looped
  edge `⟨2, 2, [1], 1⟩` survives `mutantStaleSelfLoopAfterSplit` after a DRed class split.
  Refuted directly in the Lean 4 kernel because the stale self-loop cache drops edge 2.
-/
import Spec.EclearSpec
import Spec.IncrementalEclearSpec
import IncrementalEclearProofs

open Spec.EclearSpec
open Spec.IncrementalEclearSpec

namespace Neg14StaleSelfLoopAfterSplit

theorem mutant_stale_self_loop_after_split_must_fail :
    ⟨2, 2, [1], 1⟩ ∈
      mutantStaleSelfLoopAfterSplit 0 splitUnloopPreGraph splitUnloopPostGraph := by
  decide

end Neg14StaleSelfLoopAfterSplit
