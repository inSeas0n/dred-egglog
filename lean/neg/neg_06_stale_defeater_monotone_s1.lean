/-
  neg_06_stale_defeater_monotone_s1.lean — Failing Negative Control #6 (Theorem T7b / CE-7b).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: models a buggy monotone-only Stratum-1 incremental engine that keeps a
  stale defeated verdict `false` after retracting the sole defeater (`supported = true`,
  `defeated = false`) and attempts to prove it agrees with `evalStratum1`.
-/
import DecrementalEgglog

open DecrementalEgglog

namespace Neg06StaleDefeaterMonotoneS1

def S0_after_defeater_retract : Stratum0State Unit where
  supported := fun _ => true
  defeated  := fun _ => false

theorem stale_defeater_must_fail :
    evalStratum1 S0_after_defeater_retract () = false := by
  rfl

end Neg06StaleDefeaterMonotoneS1
