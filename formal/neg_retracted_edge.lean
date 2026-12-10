/-
  neg_retracted_edge.lean — Paired Failing Negative Control for Theorem T4.
  MUST FAIL Lean 4 typechecking with non-zero exit code!

  Fault injected: attempts to certify `AllActive t` for a `ProofStep.axiomEdge`
  whose death-epoch `ep = 5` is NOT strictly greater than the deletion cutoff `t = 5`
  (i.e. a retracted/ghost edge).
-/

namespace NegRetractedEdge

inductive ProofStep (Term : Type) where
  | refl (a : Term) : ProofStep Term
  | axiomEdge (a b : Term) (epoch : Nat) : ProofStep Term

def ProofStep.AllActive {Term : Type} (t : Nat) : ProofStep Term → Prop
  | .refl _ => True
  | .axiomEdge _ _ ep => t < ep

-- Deliberately false claim: retracted edge (epoch = 5 <= cutoff t = 5) is active!
theorem ghost_edge_must_fail :
    ProofStep.AllActive 5 (ProofStep.axiomEdge (0 : Nat) 1 5) := by
  dsimp [ProofStep.AllActive]
  decide

end NegRetractedEdge
