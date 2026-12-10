/-
  neg_non_msf_cycle.lean — Paired Failing Negative Control for Theorem T2.
  MUST FAIL Lean 4 typechecking with non-zero exit code!

  Fault injected: constructs a 3-vertex triangle G with edges (0,1,w=10), (1,2,w=10), (0,2,w=5)
  and a sub-optimal non-MSF spanning tree F picking (0,1,10) and (0,2,5) (omitting (1,2,10)).
  Attempts to prove that F satisfies the Max-MSF bottleneck property `PathGe F 10 1 2`
  for the omitted heavier edge (1,2,10). Must fail typechecking!
-/

namespace NegNonMSFCycle

structure WGraph (V : Type) where
  adj  : V → V → Nat → Prop
  symm : ∀ u v w, adj u v w → adj v u w

inductive PathGe {V : Type} (G : WGraph V) (b : Nat) : V → V → Prop where
  | nil (u : V) : PathGe G b u u
  | cons {u v z : V} {w : Nat} : G.adj u v w → b ≤ w → PathGe G b v z → PathGe G b u z

def F_non_msf : WGraph Nat where
  adj u v w :=
    (w = 10 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (w = 5  ∧ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))
  symm u v w h := by
    cases h with
    | inl h1 => exact Or.inl ⟨h1.1, h1.2.elim (fun p => Or.inr ⟨p.2, p.1⟩) (fun p => Or.inl ⟨p.2, p.1⟩)⟩
    | inr h2 => exact Or.inr ⟨h2.1, h2.2.elim (fun p => Or.inr ⟨p.2, p.1⟩) (fun p => Or.inl ⟨p.2, p.1⟩)⟩

-- Deliberately false claim: non-MSF tree edge (0,2,w=5) cannot satisfy bottleneck >= 10!
theorem non_msf_cycle_must_fail : PathGe F_non_msf 10 1 2 :=
  PathGe.cons (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) (Nat.le_refl 10)
    (PathGe.cons (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) (Nat.le_refl 10)
      (PathGe.nil 2))

end NegNonMSFCycle
