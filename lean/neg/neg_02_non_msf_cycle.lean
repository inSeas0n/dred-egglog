/-
  neg_02_non_msf_cycle.lean — Failing Negative Control #2 (Theorem T2).
  MUST FAIL Lean 4.37.0 kernel elaboration with rc != 0!

  Fault injected: constructs a non-MSF spanning tree `F_non_msf` omitting edge `(1, 2, w=10)`
  and keeping `(0, 1, w=10), (0, 2, w=5)`, then attempts to prove `PathGe F_non_msf 10 1 2`
  across the bottleneck-5 edge `(0, 2, 5)`.
-/
import DecrementalEgglog

open DecrementalEgglog

namespace Neg02NonMSFCycle

def F_non_msf : WGraph Nat where
  adj u v w :=
    (w = 10 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (w = 5  ∧ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))
  symm u v w h := by
    cases h with
    | inl h1 => exact Or.inl ⟨h1.1, h1.2.elim (fun p => Or.inr ⟨p.2, p.1⟩) (fun p => Or.inl ⟨p.2, p.1⟩)⟩
    | inr h2 => exact Or.inr ⟨h2.1, h2.2.elim (fun p => Or.inr ⟨p.2, p.1⟩) (fun p => Or.inl ⟨p.2, p.1⟩)⟩

theorem non_msf_cycle_must_fail : PathGe F_non_msf 10 1 2 :=
  PathGe.cons (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) (Nat.le_refl 10)
    (PathGe.cons (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) (Nat.le_refl 10)
      (PathGe.nil 2))

end Neg02NonMSFCycle
