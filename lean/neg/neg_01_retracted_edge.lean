/-
  neg_01_retracted_edge.lean — Failing Negative Control #1 (Theorem T4).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: attempts to certify `ProofStep.AllActive 5` for a retracted
  `ProofStep.axiomEdge` with death-epoch `ep = 5` (violating `5 < 5`).
-/
import DecrementalEgglog

open DecrementalEgglog

namespace Neg01RetractedEdge

theorem ghost_edge_must_fail :
    ProofStep.AllActive 5 (ProofStep.axiomEdge (0 : Nat) 1 5) := by
  dsimp [ProofStep.AllActive]
  decide

end Neg01RetractedEdge
