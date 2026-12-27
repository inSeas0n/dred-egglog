/-
  NonVacuity.lean — Literally Zero-Axiom Non-Vacuity Inhabitants for `DecrementalEgglog`
  (CTCM-S1-02 / ESC-05 Immunization).

  Exhibits explicit finite witnesses inhabiting the primary formal predicates across
  Theorems T1, T2, T3, T4, T6, and T7:
    1. `RankSupported` + `Derivable` 2-node derivation witness (T1 / T3)
    2. `Acyclic` + `IsMaxMSF` + `IsMinMSF` + `PathAbove` 2-vertex weighted graph witness (T2)
    3. Active `ProofStep` validity witness (`AllActive` + `Valid`) (T4)
    4. `CostSupported` + `CostClosed` extraction witness & `SatisfiesTms` stratified TMS witness (T6 / T7)

  Pure `Init`-only Lean 4.37.0: literally ZERO axioms (`permitted_axioms = []`: 0 `propext`,
  0 `Classical.choice`, 0 `Quot.sound`, 0 `sorryAx`, 0 `native_decide`, 0 Mathlib).
-/
import DecrementalEgglog

namespace NonVacuity

open DecrementalEgglog

/-- Concrete 2-node base relation over `Bool` (`false` is surviving EDB base). -/
def witnessBase : Bool → Prop
  | false => True
  | true => False

/-- Concrete 1-premise derivation rule (`[false] ⊢ true`). -/
def witnessRule (ws : List Bool) (x : Bool) : Prop :=
  ws = [false] ∧ x = true

/-- Concrete surviving set `S1` containing both `false` (rank 0) and `true` (rank 1). -/
def witnessS1 : Bool → Prop := fun _ => True

def witnessRank : Bool → Nat
  | false => 0
  | true => 1

/-- Non-vacuity witness for Theorems T1 & T3 (`RankSupported` + `Derivable`). -/
theorem nonvac_t1_t3_rank_supported_inhabitant :
    RankSupported witnessBase witnessRule witnessS1 witnessRank ∧
    Derivable witnessBase witnessRule true := by
  have hInv : RankSupported witnessBase witnessRule witnessS1 witnessRank := by
    intro x _
    cases x with
    | false => exact Or.inl trivial
    | true =>
      refine Or.inr ⟨[false], ⟨rfl, rfl⟩, fun w hw => ?_⟩
      cases hw with
      | head => exact ⟨trivial, Nat.zero_lt_succ 0⟩
      | tail _ htail => cases htail
  exact ⟨hInv, well_founded_no_ghosts witnessBase witnessRule witnessS1 witnessRank hInv true trivial⟩

/-- Concrete 2-vertex undirected weighted graph with a single edge `(false, true, 5)`. -/
def witnessGraph : WGraph Bool where
  adj u v w := w = 5 ∧ ((u = false ∧ v = true) ∨ (u = true ∧ v = false))
  symm _ _ _ h := ⟨h.1, h.2.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h2 => Or.inl ⟨h2.2, h2.1⟩)⟩

/-- Non-vacuity witness for Theorem T2 (`Acyclic`, `IsMaxMSF`, `IsMinMSF`, `PathAbove`). -/
theorem nonvac_t2_msf_and_acyclic_inhabitant :
    Acyclic witnessGraph ∧
    IsMaxMSF witnessGraph witnessGraph ∧
    IsMinMSF witnessGraph witnessGraph ∧
    PathAbove witnessGraph 4 false true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w hAdj hPath
    cases hPath with
    | nil _ =>
      rcases hAdj.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · cases hu; cases hv
      · cases hu; cases hv
    | @cons _ m _ w' hStep _ =>
      have hSame : SameUndirEdge u m u v w' w := by
        rcases hAdj with ⟨rfl, hUV⟩
        rcases hStep.1 with ⟨rfl, hUM⟩
        refine ⟨rfl, ?_⟩
        rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hUM with ⟨_, rfl⟩ | ⟨hEq, _⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · cases hEq
        · rcases hUM with ⟨hEq, _⟩ | ⟨_, rfl⟩
          · cases hEq
          · exact Or.inl ⟨rfl, rfl⟩
      exact hStep.2 hSame
  · exact ⟨fun _ _ _ h => h, fun _ _ w h => PathGe.cons h (Nat.le_refl w) (PathGe.nil _)⟩
  · exact ⟨fun _ _ _ h => h, fun _ _ r h => PathLe.cons h (Nat.le_refl r) (PathLe.nil _)⟩
  · exact PathGe.cons ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ (Nat.le_refl 5) (PathGe.nil true)

/-- Non-vacuity witness for Theorem T4 (active `ProofStep` valid at threshold `t = 4`). -/
theorem nonvac_t4_active_proof_step_inhabitant :
    (ProofStep.axiomEdge false true 5).AllActive 4 ∧
    (ProofStep.axiomEdge false true 5).Valid witnessGraph.adj
      (fun _ x => x) (fun _ x _ => x) false true :=
  ⟨Nat.lt_succ_self 4, ⟨rfl, rfl, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩

/-- Concrete strictly-superior cost specification for Theorem T6. -/
def witnessCostSpec : CostSpec Unit Unit where
  leafCost _ := 1
  comb1 _ a := a + 1
  comb2 _ a b := a + b + 1
  mono1 _ _ _ h := Nat.succ_le_succ h
  mono2 _ _ _ _ _ h1 h2 := Nat.succ_le_succ (Nat.add_le_add h1 h2)
  strictSup1 _ a := Nat.lt_succ_self a
  strictSup2 _ a b :=
    ⟨Nat.lt_succ_of_le (Nat.le_add_right a b), Nat.lt_succ_of_le (Nat.le_add_left b a)⟩

/-- Concrete surviving e-graph with a single leaf witness. -/
def witnessEGraph : ActiveEGraph Unit Unit Unit where
  hasLeaf _ _ := True
  hasApp1 _ _ _ := False
  hasApp2 _ _ _ _ := False

/-- Concrete converged Stratum-0 state for Theorem T7 (`false` active, `true` defeated). -/
def witnessStratum0 : Stratum0State Bool where
  supported _ := true
  defeated b := b

/-- Non-vacuity witness for Theorems T6 & T7 (`CostSupported`, `CostClosed`, `SatisfiesTms`). -/
theorem nonvac_t6_t7_extract_and_tms_inhabitant :
    CostSupported witnessEGraph witnessCostSpec (fun _ => some 1) ∧
    CostClosed witnessEGraph witnessCostSpec (fun _ => some 1) ∧
    SatisfiesTms witnessStratum0 (evalStratum1 witnessStratum0) ∧
    evalStratum1 witnessStratum0 false = true ∧
    evalStratum1 witnessStratum0 true = false := by
  refine ⟨?_, ?_, evalStratum1_satisfies witnessStratum0, rfl, rfl⟩
  · intro _ k hk
    cases hk
    exact Or.inl ⟨(), trivial, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro _ _ _; exact Nat.le_refl 1
    · intro _ _ _ _ h _; exact False.elim h
    · intro _ _ _ _ _ _ h _ _; exact False.elim h

end NonVacuity
