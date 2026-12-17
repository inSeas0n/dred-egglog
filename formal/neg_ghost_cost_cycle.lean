/-
  neg_ghost_cost_cycle.lean — Paired Failing Negative Control for Theorem T6a.
  MUST FAIL Lean 4 typechecking with non-zero exit code!

  Fault injected: attempts to instantiate a strictly-superior `CostSpec` with a
  zero-cost unary operator (`comb1 _ a := a`) so a mutual 2-class cycle
  (`true` supported by `false`, `false` supported by `true`) with NO base leaves
  can sustain a finite ghost cost `some 1`, violating strict superiority (`a < comb1 op a`).
-/

namespace NegGhostCostCycle

structure StrictUnaryCost where
  comb1 : Unit → Nat → Nat
  strictSup1 : ∀ op a, a < comb1 op a

-- Deliberately false claim: zero-cost unary wrapper `comb1 _ a := a` cannot satisfy `a < a`!
def zeroCostMustFail : StrictUnaryCost where
  comb1 := fun _ a => a
  strictSup1 := fun _ a => Nat.le_refl a

end NegGhostCostCycle
