import OptimisticRollback

/-!
# The Theorems of `dred-egglog` (`DRed-CC`, `DRed-Extract`, `DRed-TMS`, `OptimisticRollback`), Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib, `0` external libraries):
- Definitional `example`s verify by `rfl` how core predicates and evaluators unfold into
  primitive Lean `Init` types (`Nat`, `Bool`, `List`, `Option`, `Prop`).
- All 22 flagship theorems (`T1`, `T2a–e`, `T3a–b`, `T4a–c`, `T6a–d`, `T7a–d`, plus
  `OptimisticRollback` v1.3.0 rollback exactness, commit monotonicity, and non-vacuity)
  are restated as anonymous `example`s with full un-abbreviated types.
- Every `#guard_msgs` block pins the live axiom footprint to literally ZERO axioms
  (`does not depend on any axioms` — zero `propext`, zero `Classical.choice`,
  zero `Quot.sound`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
-/

open DecrementalEgglog
open OptimisticRollback

namespace DecrementalEgglog.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example {α : Type u} (Base : α → Prop) (Rule : List α → α → Prop)
    (S1 : α → Prop) (rank : α → Nat) :
    RankSupported Base Rule S1 rank =
      (∀ x, S1 x → Base x ∨ ∃ ws : List α, Rule ws x ∧ ∀ w, w ∈ ws → S1 w ∧ rank w < rank x) := rfl

example {V : Type u} (G : WGraph V) (t : Nat) (u v : V) :
    PathAbove G t u v = PathGe G (t + 1) u v := rfl

example {V : Type u} (G F : WGraph V) :
    IsMaxMSF G F = (Subgraph F G ∧ ∀ u v w, G.adj u v w → PathGe F w u v) := rfl

example {V : Type u} (G F : WGraph V) :
    IsMinMSF G F = (Subgraph F G ∧ ∀ u v r, G.adj u v r → PathLe F r u v) := rfl

example {Term : Type u} (t ep : Nat) (a b : Term) :
    ProofStep.AllActive t (ProofStep.axiomEdge a b ep) = (t < ep) := rfl

example {Op : Type u} {Leaf : Type v} (cs : CostSpec Op Leaf) (l : Leaf) :
    exprCost cs (.leaf l) = cs.leafCost l := rfl

example {α : Type u} (S0 : Stratum0State α) (x : α) :
    evalStratum1 S0 x = (S0.supported x && !(S0.defeated x)) := rfl

example {α : Type u} (S0 : Stratum0State α) (m : α → Bool) :
    SatisfiesTms S0 m = (∀ x, m x = true ↔ S0.supported x = true ∧ S0.defeated x = false) := rfl

example {V : Type u} (G : TaggedGraph V) (ep : Nat) (u v : V) (t : Nat) :
    (retractEpoch G ep).edge u v t = (G.edge u v t ∧ t ≠ ep) := rfl

example {V : Type u} (G : TaggedGraph V) (ep : Nat) (u v : V) (t : Nat) :
    (commitEpoch G ep).edge u v t =
      ((t = 0 ∧ (G.edge u v 0 ∨ G.edge u v ep)) ∨ (t ≠ 0 ∧ t ≠ ep ∧ G.edge u v t)) := rfl

/-! ## Theorem T1: Well-Founded Rank Acyclicity (1 Flagship Theorem) -/

example {α : Type u} (Base : α → Prop) (Rule : List α → α → Prop)
    (S1 : α → Prop) (rank : α → Nat)
    (hInv : RankSupported Base Rule S1 rank) :
    ∀ x, S1 x → Derivable Base Rule x :=
  DecrementalEgglog.well_founded_no_ghosts Base Rule S1 rank hInv

/-! ## Theorem T2: Rank-MSF Bottleneck Optimality & Cut Re-Linking (5 Flagship Theorems) -/

example {V : Type u} (G F : WGraph V) (hMSF : IsMaxMSF G F) (t : Nat) (u v : V) :
    PathAbove G t u v ↔ PathAbove F t u v :=
  DecrementalEgglog.msf_survival_bottleneck_iff G F hMSF t u v

example {V : Type u} (G F : WGraph V) (hMSF : IsMinMSF G F) (k : Nat) (u v : V) :
    PathLt G k u v ↔ PathLt F k u v :=
  DecrementalEgglog.msf_rank_bottleneck_iff G F hMSF k u v

example {V : Type u} (F' : WGraph V) (a b : V) (w0 : Nat)
    (hAc : Acyclic F') (hDisconn : ¬ Path F' a b) :
    Acyclic (addEdge F' a b w0) :=
  DecrementalEgglog.relink_preserves_acyclic F' a b w0 hAc hDisconn

example {V : Type u} [DecidableEq V]
    (G F : WGraph V) (x y a b : V) (w_del w_rep : Nat)
    (hMSF : IsMaxMSF G F) (hAc : Acyclic F)
    (hInF : F.adj x y w_del)
    (hRepInG' : (removeEdge G x y w_del).adj a b w_rep)
    (hRepCross : ¬ Path (removeEdge F x y w_del) a b)
    (hRepMax : ∀ p q w, (removeEdge G x y w_del).adj p q w →
      ¬ Path (removeEdge F x y w_del) p q → w ≤ w_rep) :
    Acyclic (addEdge (removeEdge F x y w_del) a b w_rep) ∧
    IsMaxMSF (removeEdge G x y w_del) (addEdge (removeEdge F x y w_del) a b w_rep) :=
  DecrementalEgglog.msf_relink_preserves_max_msf G F x y a b w_del w_rep
    hMSF hAc hInF hRepInG' hRepCross hRepMax

example {V : Type u} [DecidableEq V]
    (G F : WGraph V) (x y a b : V) (r_del r_rep : Nat)
    (hMSF : IsMinMSF G F) (hAc : Acyclic F)
    (hInF : F.adj x y r_del)
    (hRepInG' : (removeEdge G x y r_del).adj a b r_rep)
    (hRepCross : ¬ Path (removeEdge F x y r_del) a b)
    (hRepMin : ∀ p q r, (removeEdge G x y r_del).adj p q r →
      ¬ Path (removeEdge F x y r_del) p q → r_rep ≤ r) :
    Acyclic (addEdge (removeEdge F x y r_del) a b r_rep) ∧
    IsMinMSF (removeEdge G x y r_del) (addEdge (removeEdge F x y r_del) a b r_rep) :=
  DecrementalEgglog.msf_relink_preserves_min_msf G F x y a b r_del r_rep
    hMSF hAc hInF hRepInG' hRepCross hRepMin

/-! ## Theorem T3: DRed-CC Knaster-Tarski Sandwich & Pointwise Exactness (2 Flagship Theorems) -/

example {D : Type u} (P : Poset D) (T : D → D)
    (S_star S1 S2 : D)
    (hStar : IsLeastFixpoint P T S_star)
    (hSound : P.le S1 S_star)
    (hSat : IsLeastFixpointAbove P T S1 S2) :
    S2 = S_star :=
  DecrementalEgglog.dred_cc_sandwich P T S_star S1 S2 hStar hSound hSat

example {α : Type u}
    (Base : α → Prop) (Rule : List α → α → Prop)
    (S1 S2 : α → Prop) (rank : α → Nat)
    (hPhase1 : RankSupported Base Rule S1 rank)
    (hS2_closed : ∀ x, ImmediateConsequence Base Rule S2 x → S2 x)
    (hS2_minimal_above : ∀ Y : α → Prop,
        (∀ x, ImmediateConsequence Base Rule Y x → Y x) →
        (∀ x, S1 x → Y x) →
        (∀ x, S2 x → Y x)) :
    ∀ x, S2 x ↔ Derivable Base Rule x :=
  DecrementalEgglog.decremental_exactness_pointwise Base Rule S1 S2 rank
    hPhase1 hS2_closed hS2_minimal_above

/-! ## Theorem T4: Proof-Path Uniqueness & Equality Interpreter Soundness (3 Flagship Theorems) -/

example {V : Type u} [DecidableEq V]
    (F : WGraph V) (t : Nat)
    (hAc : Acyclic F) (hUniq : UniqueEdgeEpoch F) :
    ∀ {u v : V} (w1 w2 : WalkAbove F t u v),
      NoDup w1.vertices → NoDup w2.vertices → w1 = w2 :=
  DecrementalEgglog.forest_simple_walk_unique F t hAc hUniq

example {Term : Type u} {α : Type v}
    (Hyps : Term → Term → Nat → Prop)
    (app1 : Nat → Term → Term)
    (app2 : Nat → Term → Term → Term)
    (eval : Term → α)
    (f1 : Nat → α → α)
    (f2 : Nat → α → α → α)
    (hApp1 : ∀ op x, eval (app1 op x) = f1 op (eval x))
    (hApp2 : ∀ op x y, eval (app2 op x y) = f2 op (eval x) (eval y))
    (t : Nat)
    (hActiveSound : ∀ a b ep, t < ep → Hyps a b ep → eval a = eval b) :
    ∀ (p : ProofStep Term) (lhs rhs : Term),
      p.Valid Hyps app1 app2 lhs rhs →
      p.AllActive t →
      eval lhs = eval rhs :=
  DecrementalEgglog.proofStep_eval_sound Hyps app1 app2 eval f1 f2 hApp1 hApp2 t hActiveSound

example {Term : Type u} {α : Type v} [DecidableEq Term]
    (F : WGraph Term) (t : Nat)
    (hAc : Acyclic F) (hUniq : UniqueEdgeEpoch F)
    (app1 : Nat → Term → Term) (app2 : Nat → Term → Term → Term)
    (eval : Term → α) (f1 : Nat → α → α) (f2 : Nat → α → α → α)
    (hApp1 : ∀ op x, eval (app1 op x) = f1 op (eval x))
    (hApp2 : ∀ op x y, eval (app2 op x y) = f2 op (eval x) (eval y))
    (hActiveSound : ∀ a b ep, t < ep → F.adj a b ep → eval a = eval b)
    {u v : Term} (w : WalkAbove F t u v) :
    let sp := (eraseLoops w).1
    NoDup sp.vertices ∧
    (∀ sp' : WalkAbove F t u v, NoDup sp'.vertices → sp' = sp) ∧
    (∀ e, e ∈ sp.edges → F.adj e.1 e.2.1 e.2.2 ∧ t < e.2.2) ∧
    (walkToProof sp).AllActive t ∧
    eval u = eval v :=
  DecrementalEgglog.extract_surviving_forest_proof F t hAc hUniq app1 app2
    eval f1 f2 hApp1 hApp2 hActiveSound w

/-! ## Theorem T6: DRed-Extract Strictly-Superior Cost Extraction (4 Flagship Theorems) -/

example {C : Type u} {Op : Type v} {Leaf : Type w}
    (G : ActiveEGraph C Op Leaf) (cs : CostSpec Op Leaf) (cost : C → Option Nat)
    (hSup : CostSupported G cs cost) :
    ∀ c k, cost c = some k →
      ∃ e : ExtractExpr Op Leaf, DerivesClass G c e ∧ exprCost cs e = k :=
  DecrementalEgglog.strict_superior_no_ghost_costs G cs cost hSup

example {C : Type u} {Op : Type v} {Leaf : Type w}
    (G : ActiveEGraph C Op Leaf) (cs : CostSpec Op Leaf) (cost : C → Option Nat)
    (hClosed : CostClosed G cs cost) :
    ∀ {c : C} {e : ExtractExpr Op Leaf},
      DerivesClass G c e →
      ∃ k, cost c = some k ∧ k ≤ exprCost cs e :=
  DecrementalEgglog.knuth_fixpoint_globally_optimal G cs cost hClosed

example {C : Type u} {Op : Type v} {Leaf : Type w}
    (G : ActiveEGraph C Op Leaf) (cs : CostSpec Op Leaf) (cost : C → Option Nat)
    (hSup : CostSupported G cs cost)
    (hClosed : CostClosed G cs cost) :
    (∀ c k, cost c = some k →
      (∃ eStar, DerivesClass G c eStar ∧ exprCost cs eStar = k) ∧
      (∀ e, DerivesClass G c e → k ≤ exprCost cs e)) ∧
    (∀ c, cost c = none → ¬ ∃ e, DerivesClass G c e) :=
  DecrementalEgglog.dred_extract_exact_optimum G cs cost hSup hClosed

example {Term : Type u} {Leaf : Type v} {α : Type w}
    (F : WGraph Term) (t : Nat)
    (mkLeaf : Leaf → Term)
    (app1 : Nat → Term → Term)
    (app2 : Nat → Term → Term → Term)
    (eval : Term → α)
    (f1 : Nat → α → α)
    (f2 : Nat → α → α → α)
    (hApp1 : ∀ op x, eval (app1 op x) = f1 op (eval x))
    (hApp2 : ∀ op x y, eval (app2 op x y) = f2 op (eval x) (eval y))
    (hActiveSound : ∀ a b ep, t < ep → F.adj a b ep → eval a = eval b)
    {orig : Term} {e : ExtractExpr Nat Leaf}
    (ew : ExtractWitness F t mkLeaf app1 app2 orig e) :
    (compileExtractProof ew).AllActive t ∧
    (compileExtractProof ew).Valid F.adj app1 app2 orig (embedExtractExpr mkLeaf app1 app2 e) ∧
    eval orig = eval (embedExtractExpr mkLeaf app1 app2 e) :=
  DecrementalEgglog.explain_extraction_synth_sound F t mkLeaf app1 app2
    eval f1 f2 hApp1 hApp2 hActiveSound ew

/-! ## Theorem T7: DRed-TMS 2-Pass Stratified Negation Exactness (4 Flagship Theorems) -/

example {α : Type u} (S0 : Stratum0State α)
    (m1 m2 : α → Bool)
    (h1 : SatisfiesTms S0 m1) (h2 : SatisfiesTms S0 m2) :
    ∀ x, m1 x = m2 x :=
  DecrementalEgglog.tms_stratified_eval_unique S0 m1 m2 h1 h2

example {α : Type u}
    (S0 S0' : Stratum0State α) (x : α)
    (hSup0 : S0.supported x = true)
    (hDef0 : S0.defeated x = true)
    (hSup1 : S0'.supported x = true)
    (hDef1 : S0'.defeated x = false) :
    evalStratum1 S0 x = false ∧ evalStratum1 S0' x = true :=
  DecrementalEgglog.tms_retract_defeater_restores S0 S0' x hSup0 hDef0 hSup1 hDef1

example {α : Type u}
    (S0' : Stratum0State α) (x : α)
    (hNoSup : S0'.supported x = false) :
    evalStratum1 S0' x = false :=
  DecrementalEgglog.tms_retract_support_evicts S0' x hNoSup

example {α : Type u}
    (BaseSup BaseDef : α → Prop)
    (RuleSup RuleDef : List α → α → Prop)
    (SupS1 SupS2 DefS1 DefS2 : α → Prop)
    (rankSup rankDef : α → Nat)
    (hSupP1 : RankSupported BaseSup RuleSup SupS1 rankSup)
    (hSupClosed : ∀ x, ImmediateConsequence BaseSup RuleSup SupS2 x → SupS2 x)
    (hSupMin : ∀ Y : α → Prop,
        (∀ x, ImmediateConsequence BaseSup RuleSup Y x → Y x) →
        (∀ x, SupS1 x → Y x) →
        (∀ x, SupS2 x → Y x))
    (hDefP1 : RankSupported BaseDef RuleDef DefS1 rankDef)
    (hDefClosed : ∀ x, ImmediateConsequence BaseDef RuleDef DefS2 x → DefS2 x)
    (hDefMin : ∀ Y : α → Prop,
        (∀ x, ImmediateConsequence BaseDef RuleDef Y x → Y x) →
        (∀ x, DefS1 x → Y x) →
        (∀ x, DefS2 x → Y x))
    (S0_inc S0_reb : Stratum0State α)
    (hIncSup : ReflectsPred S0_inc.supported SupS2)
    (hIncDef : ReflectsPred S0_inc.defeated DefS2)
    (hRebSup : ReflectsPred S0_reb.supported (Derivable BaseSup RuleSup))
    (hRebDef : ReflectsPred S0_reb.defeated (Derivable BaseDef RuleDef)) :
    ∀ x, evalStratum1 S0_inc x = evalStratum1 S0_reb x :=
  DecrementalEgglog.tms_incremental_rebuild_exact
    BaseSup BaseDef RuleSup RuleDef SupS1 SupS2 DefS1 DefS2 rankSup rankDef
    hSupP1 hSupClosed hSupMin hDefP1 hDefClosed hDefMin
    S0_inc S0_reb hIncSup hIncDef hRebSup hRebDef

/-! ## Theorem T8: Optimistic Equality Saturation + DRed Rollback Proofs (3 Flagship Theorems) -/

example {V : Type u}
    (G_base G_spec : TaggedGraph V) (Rule : List (V × V) → (V × V) → Prop)
    (ep : Nat) (hEpPos : ep ≠ 0)
    (hBaseTag : ∀ u v t, G_base.edge u v t → t = 0)
    (hExt : ∀ u v t, t ≠ ep → (G_spec.edge u v t ↔ G_base.edge u v t))
    (S1 S2 : (V × V) → Prop) (rank : (V × V) → Nat)
    (hPhase1 : RankSupported (EqBase (retractEpoch G_spec ep)) (EqRule Rule) S1 rank)
    (hS2_closed : ∀ p, ImmediateConsequence (EqBase (retractEpoch G_spec ep)) (EqRule Rule) S2 p → S2 p)
    (hS2_min : ∀ Y : (V × V) → Prop,
        (∀ p, ImmediateConsequence (EqBase (retractEpoch G_spec ep)) (EqRule Rule) Y p → Y p) →
        (∀ p, S1 p → Y p) →
        (∀ p, S2 p → Y p)) :
    ∀ u v : V, S2 (u, v) ↔ SpecEquiv G_base Rule u v :=
  OptimisticRollback.optimistic_rollback_restores_base_equiv
    G_base G_spec Rule ep hEpPos hBaseTag hExt S1 S2 rank hPhase1 hS2_closed hS2_min

example {V : Type u}
    (G_base G_spec : TaggedGraph V) (Rule : List (V × V) → (V × V) → Prop)
    (ep : Nat)
    (hBaseSub : ∀ u v, G_base.edge u v 0 → G_spec.edge u v 0)
    (hBaseTag : ∀ u v t, G_base.edge u v t → t = 0) :
    (∀ u v : V, SpecEquiv G_base Rule u v → SpecEquiv (commitEpoch G_spec ep) Rule u v) ∧
    (∀ u v : V, SpecEquiv G_spec Rule u v ↔ SpecEquiv (commitEpoch G_spec ep) Rule u v) :=
  OptimisticRollback.optimistic_commit_monotone G_base G_spec Rule ep hBaseSub hBaseTag

example :
    RankSupported (EqBase (retractEpoch witnessSpecGraph 1)) (EqRule witnessRule)
      witnessRollbackSet witnessRollbackRank ∧
    SpecEquiv witnessSpecGraph witnessRule .a .c ∧
    SpecEquiv (commitEpoch witnessSpecGraph 1) witnessRule .a .b ∧
    SpecEquiv (commitEpoch witnessSpecGraph 1) witnessRule .a .c ∧
    witnessRollbackSet (.a, .b) ∧
    ¬ witnessRollbackSet (.a, .c) ∧
    ¬ SpecEquiv witnessBaseGraph witnessRule .a .c :=
  OptimisticRollback.optimistic_non_vacuity_witness

/-! ## Strict Literally Zero-Axiom Pinning (`permitted_axioms = []`, 22/22 Flagship Theorems) -/

/-- info: 'DecrementalEgglog.well_founded_no_ghosts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.well_founded_no_ghosts

/-- info: 'DecrementalEgglog.msf_survival_bottleneck_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.msf_survival_bottleneck_iff

/-- info: 'DecrementalEgglog.msf_rank_bottleneck_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.msf_rank_bottleneck_iff

/-- info: 'DecrementalEgglog.relink_preserves_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.relink_preserves_acyclic

/-- info: 'DecrementalEgglog.msf_relink_preserves_max_msf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.msf_relink_preserves_max_msf

/-- info: 'DecrementalEgglog.msf_relink_preserves_min_msf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.msf_relink_preserves_min_msf

/-- info: 'DecrementalEgglog.dred_cc_sandwich' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.dred_cc_sandwich

/-- info: 'DecrementalEgglog.decremental_exactness_pointwise' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.decremental_exactness_pointwise

/-- info: 'DecrementalEgglog.forest_simple_walk_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.forest_simple_walk_unique

/-- info: 'DecrementalEgglog.proofStep_eval_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.proofStep_eval_sound

/-- info: 'DecrementalEgglog.extract_surviving_forest_proof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.extract_surviving_forest_proof

/-- info: 'DecrementalEgglog.strict_superior_no_ghost_costs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.strict_superior_no_ghost_costs

/-- info: 'DecrementalEgglog.knuth_fixpoint_globally_optimal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.knuth_fixpoint_globally_optimal

/-- info: 'DecrementalEgglog.dred_extract_exact_optimum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.dred_extract_exact_optimum

/-- info: 'DecrementalEgglog.explain_extraction_synth_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.explain_extraction_synth_sound

/-- info: 'DecrementalEgglog.tms_stratified_eval_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.tms_stratified_eval_unique

/-- info: 'DecrementalEgglog.tms_retract_defeater_restores' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.tms_retract_defeater_restores

/-- info: 'DecrementalEgglog.tms_retract_support_evicts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.tms_retract_support_evicts

/-- info: 'DecrementalEgglog.tms_incremental_rebuild_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DecrementalEgglog.tms_incremental_rebuild_exact

/-- info: 'OptimisticRollback.optimistic_rollback_restores_base_equiv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms OptimisticRollback.optimistic_rollback_restores_base_equiv

/-- info: 'OptimisticRollback.optimistic_commit_monotone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms OptimisticRollback.optimistic_commit_monotone

/-- info: 'OptimisticRollback.optimistic_non_vacuity_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms OptimisticRollback.optimistic_non_vacuity_witness

end DecrementalEgglog.Challenge
