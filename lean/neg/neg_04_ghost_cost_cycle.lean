/-
  neg_04_ghost_cost_cycle.lean — Failing Negative Control #4 (Theorem T6a).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: attempts to construct a `DecrementalEgglog.CostSpec` with a zero-cost
  unary operator (`comb1 _ a := a`), violating strict superiority (`a < comb1 op a`).
-/
import DecrementalEgglog

open DecrementalEgglog

namespace Neg04GhostCostCycle

def zeroCostUnaryMustFail : CostSpec Unit Unit where
  leafCost := fun _ => 1
  comb1 := fun _ a => a
  comb2 := fun _ a b => a + b + 1
  mono1 := fun _ _ _ h => h
  mono2 := fun _ _ _ _ _ h1 h2 => Nat.succ_le_succ (Nat.add_le_add h1 h2)
  strictSup1 := fun _ a => Nat.le_refl a
  strictSup2 := fun _ a b =>
    ⟨Nat.lt_succ_of_le (Nat.le_add_right a b), Nat.lt_succ_of_le (Nat.le_add_left b a)⟩

end Neg04GhostCostCycle
