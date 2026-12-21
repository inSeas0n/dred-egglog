/-
  neg_05_non_stratified_tms_cycle.lean — Failing Negative Control #5 (Theorem T7a / CE-7a).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: attempts to exhibit a consistent Boolean model `m : Unit → Bool` for an
  unstratified self-negating Stratum-1 rule `m () = true ↔ m () = false` (mutual/self
  negation cycle violating stratification).
-/
import DecrementalEgglog

open DecrementalEgglog

namespace Neg05NonStratifiedTmsCycle

def UnstratifiedSelfNeg (m : Unit → Bool) : Prop :=
  ∀ x, m x = true ↔ m x = false

theorem non_stratified_model_must_fail : ∃ m : Unit → Bool, UnstratifiedSelfNeg m := by
  refine ⟨fun _ => evalStratum1 ⟨fun _ => true, fun _ => false⟩ (), ?_⟩
  intro x
  constructor
  · intro _; rfl
  · intro _; rfl

end Neg05NonStratifiedTmsCycle
