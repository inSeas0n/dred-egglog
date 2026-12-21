/-
  neg_07_non_superior_cost_self_loop.lean — Failing Negative Control #7 (Theorem T6b/c).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: attempts to instantiate a `CostSpec` whose binary combiner `comb2 _ a b := Nat.max a b`
  is monotone (`a1 ≤ a2 ∧ b1 ≤ b2 → max a1 b1 ≤ max a2 b2`) yet fails strict superiority
  (`a < max a b ∧ b < max a b`), which would allow binary self-loops to sustain ghost costs.
-/
import DecrementalEgglog

open DecrementalEgglog

namespace Neg07NonSuperiorCostSelfLoop

def nonSuperiorBinaryMustFail : CostSpec Unit Unit where
  leafCost := fun _ => 1
  comb1 := fun _ a => a + 1
  comb2 := fun _ a b => if a ≤ b then b else a
  mono1 := fun _ _ _ h => Nat.succ_le_succ h
  mono2 := fun _ a1 a2 b1 b2 h1 h2 => by
    split
    · split
      · exact h2
      · exact Nat.le_trans h2 (Nat.le_of_not_le ‹¬ a2 ≤ b2›)
    · split
      · exact Nat.le_trans h1 ‹a2 ≤ b2›
      · exact h1
  strictSup1 := fun _ a => Nat.lt_succ_self a
  strictSup2 := fun _ a b => ⟨Nat.le_refl a, Nat.le_refl b⟩

end Neg07NonSuperiorCostSelfLoop
