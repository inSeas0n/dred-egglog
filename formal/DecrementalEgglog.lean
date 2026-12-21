/-
  DecrementalEgglog.lean — Pure Lean 4.37.0 (`Init`-only, zero external dependencies, zero Mathlib)
  kernel-checked formalization of Proof-Carrying Decremental Egglog (DRed-CC v2), Incremental
  Proof-Carrying Extraction (DRed-Extract), and 2-Pass Stratified Truth Maintenance (DRed-TMS):

    1. Theorem T1 (`well_founded_no_ghosts`):
       Over an arbitrary universe `α` of derivation items (equivalence edges, Datalog facts,
       lattice points, and F1 Skolem terms), if every surviving item `x ∈ S1` after Phase 1
       either belongs to the surviving EDB `Base` or has a finite witness list of premises
       all in `S1` with strictly smaller `Nat` rank `rank w < rank x`, then EVERY `x ∈ S1`
       is inductively derivable from `Base` alone (`Derivable Base Rule x`).
       Zero ghost cycles are mathematically possible (unbounded universe, no finite-N bound).

    2. Theorem T2 (`msf_survival_bottleneck_iff`, `msf_rank_bottleneck_iff`,
       `relink_preserves_acyclic`, `msf_relink_preserves_max_msf`, `msf_relink_preserves_min_msf`):
       Rank-MSF Bottleneck Optimality & Cycle Property over arbitrary weighted undirected graphs:
       - Max-MSF (death-epoch / survival-time formulation): every edge `(u, v, w)` of `G` has a
         path in `F` whose edges all have epoch `≥ w` iff `F` preserves exact survival connectivity
         at every deletion threshold `t` (`PathAbove G t u v ↔ PathAbove F t u v`).
       - Order-dual Min-Rank MSF (derivation-rank formulation matching `connForest`): every edge
         `(u, v, r)` of `G` has a path in `F` whose edges all have rank `≤ r` iff `F` preserves
         exact rank-bounded connectivity (`PathLt G k u v ↔ PathLt F k u v`).
       - Cut Re-Linking Safety & Optimality: cutting a tree edge `e_del` and re-linking on a
         maximum-survival-epoch (resp. minimum-rank) crossing bridge preserves BOTH acyclicity
         (`Acyclic`) and MSF optimality (`IsMaxMSF` / `IsMinMSF`).

    3. Theorem T3 (`dred_cc_sandwich`, `decremental_exactness_pointwise`):
       Over an arbitrary partial order `(D, le)` and monotone immediate-consequence operator `T`,
       if `S_star` is the least fixpoint of `T`, `S1 ≤ S_star` (Phase 1 via T1), and `S2` is the
       least fixpoint above `S1` (Phase 2/3 semi-naive saturation), then `S2 = S_star`.

    4. Theorem T4 (`forest_simple_walk_unique`, `eraseLoops`, `proofStep_eval_sound`,
       `extract_surviving_forest_proof`):
       Decremental Proof-Path Acyclicity & Equality Interpreter Soundness:
       - Extracting the unique simple (`NoDup`) path in a surviving spanning forest after deleting
         all edges with `epoch ≤ t` yields a cycle-free proof witness whose edges are ALL active
         (`t < epoch`, zero retracted/ghost edges).
       - The equality proof interpreter (`ProofStep.eval_sound`) soundly derives `eval a = eval b`
         using ONLY surviving active (`t < epoch`) hypotheses, with full congruence (`congr1`/`congr2`),
         symmetry, transitivity, and reflexivity.

    5. Theorem T6 (`strict_superior_no_ghost_costs`, `knuth_fixpoint_globally_optimal`,
       `dred_extract_exact_optimum`, `explain_extraction_synth_sound`):
       Strictly-Superior Decremental Cost Extraction (`DRed-Extract`) zero-ghost well-foundedness,
       Knuth-Dijkstra global optimality, exact optimum characterization, and synthesized
       `synth_*` proof-carrying extraction soundness.

    6. Theorem T7 (`tms_stratified_eval_unique`, `tms_retract_defeater_restores`,
       `tms_retract_support_evicts`, `tms_incremental_rebuild_exact`):
       DRed-TMS 2-Pass Stratified Negation Exactness over converged Stratum-0 DRed-CC fixpoints:
       unique minimal Stratum-1 model, anti-monotone restoration upon defeater retraction,
       zero-ghost eviction upon sole-support retraction, and end-to-end pointwise exactness
       against full `RebuildFromBase`.

  Scope Disclosure:
    This file kernel-checks Theorems T1, T2, T3, T4, T6, and T7 (19 flagship theorems) directly
    in Lean 4.37.0's core `Init` logic with literally zero axioms (`does not depend on any axioms`
    — zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`, zero Mathlib).
    Theorem T5 (F1 Skolem `termRank` congruence acyclicity), bounded T1–T7 proofs, and explicit
    SAT falsification models (CE-1a, CE-1b, CE-1d, CE-4c, CE-Skolem, CE-6, CE-7a, CE-7b) are
    verified in `formal/z3_proof_dred_cc.py`.
    The concrete Go runtime (Tier-S/Tier-L LCT+ETT, DRed-Extract, PureInit437 `dred-proof-cli`,
    and `dred-tms`) is verified via golden-vector differential parity, fuzzing, and live Lean
    4.37.0 compilation across `golden_vectors_test.go`, `extract_test.go`, `lean_emit_test.go`,
    `proof_explain_test.go`, `adversarial_test.go`, and `cmd/dred-{proof-cli,tms}`.
-/

namespace DecrementalEgglog

-- =============================================================================
-- Theorem T1: Well-Founded Rank Acyclicity => Zero Ghost Derivations
-- =============================================================================

/-- Inductive least fixpoint (from-scratch derivability from surviving `Base` facts). -/
inductive Derivable {α : Type u} (Base : α → Prop) (Rule : List α → α → Prop) : α → Prop where
  | base {x : α} : Base x → Derivable Base Rule x
  | step {ws : List α} {x : α} :
      Rule ws x →
      (∀ w, w ∈ ws → Derivable Base Rule w) →
      Derivable Base Rule x

/-- Well-founded rank-stratified support invariant after Phase 1 Over-Deletion. -/
def RankSupported {α : Type u} (Base : α → Prop) (Rule : List α → α → Prop)
    (S1 : α → Prop) (rank : α → Nat) : Prop :=
  ∀ x, S1 x →
    Base x ∨
    ∃ ws : List α, Rule ws x ∧ ∀ w, w ∈ ws → S1 w ∧ rank w < rank x

/--
  Theorem T1 (`well_founded_no_ghosts`):
  If `S1` satisfies `RankSupported Base Rule S1 rank`, then EVERY element of `S1`
  is inductively derivable from `Base` alone (zero ghost cycles).
  Proved for arbitrary universe `α` via strong induction on `rank x : Nat`.
-/
theorem well_founded_no_ghosts {α : Type u}
    (Base : α → Prop) (Rule : List α → α → Prop)
    (S1 : α → Prop) (rank : α → Nat)
    (hInv : RankSupported Base Rule S1 rank) :
    ∀ x, S1 x → Derivable Base Rule x := by
  suffices h : ∀ n : Nat, ∀ y : α, rank y ≤ n → S1 y → Derivable Base Rule y by
    intro x hx
    exact h (rank x) x (Nat.le_refl (rank x)) hx
  intro n
  induction n with
  | zero =>
      intro y hyLe hyS1
      cases hInv y hyS1 with
      | inl hBase =>
          exact Derivable.base hBase
      | inr hWit =>
          rcases hWit with ⟨ws, hRule, hPrems⟩
          refine Derivable.step hRule (fun w hw => ?_)
          have ⟨_, hwLt⟩ := hPrems w hw
          exact False.elim (Nat.not_lt_zero (rank w) (Nat.lt_of_lt_of_le hwLt hyLe))
  | succ m ih =>
      intro y hyLe hyS1
      cases hInv y hyS1 with
      | inl hBase =>
          exact Derivable.base hBase
      | inr hWit =>
          rcases hWit with ⟨ws, hRule, hPrems⟩
          refine Derivable.step hRule (fun w hw => ?_)
          have ⟨hwS1, hwLt⟩ := hPrems w hw
          exact ih w (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hwLt hyLe)) hwS1

-- =============================================================================
-- Theorem T2: Rank-MSF Bottleneck Optimality, Cycle Property & Cut Re-Linking
-- =============================================================================

/-- Weighted undirected multigraph over arbitrary vertex type `V` with `Nat` edge weights
    (modeling either survival death-epochs to maximize, or derivation ranks to minimize). -/
structure WGraph (V : Type u) where
  adj  : V → V → Nat → Prop
  symm : ∀ u v w, adj u v w → adj v u w

/-- Undirected edge identity modulo endpoint swap. -/
def SameUndirEdge {V : Type u} (u v a b : V) (w w0 : Nat) : Prop :=
  w = w0 ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))

theorem sameUndirEdge_symm_left {V : Type u} {u v a b : V} {w w0 : Nat}
    (h : SameUndirEdge u v a b w w0) : SameUndirEdge v u a b w w0 :=
  ⟨h.1, h.2.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h2 => Or.inl ⟨h2.2, h2.1⟩)⟩

theorem sameUndirEdge_symm_right {V : Type u} {u v a b : V} {w w0 : Nat}
    (h : SameUndirEdge u v a b w w0) : SameUndirEdge u v b a w w0 :=
  ⟨h.1, h.2.elim (fun h1 => Or.inr h1) (fun h2 => Or.inl h2)⟩

theorem sameUndirEdge_trans_eq {V : Type u} {u v x y a b : V} {w w1 w2 : Nat}
    (h1 : SameUndirEdge u v x y w w1) (h2 : SameUndirEdge x y a b w1 w2) :
    SameUndirEdge u v a b w w2 := by
  rcases h1 with ⟨rfl, h1p⟩
  rcases h2 with ⟨rfl, h2p⟩
  refine ⟨rfl, ?_⟩
  rcases h1p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2p
  · exact h2p.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)

/-- Delete undirected weighted edge `(a, b, w0)` from `G`. -/
def removeEdge {V : Type u} (G : WGraph V) (a b : V) (w0 : Nat) : WGraph V where
  adj u v w := G.adj u v w ∧ ¬ SameUndirEdge u v a b w w0
  symm u v w h := ⟨G.symm u v w h.1, fun hs => h.2 (sameUndirEdge_symm_left hs)⟩

/-- Insert undirected weighted edge `(a, b, w0)` into `G`. -/
def addEdge {V : Type u} (G : WGraph V) (a b : V) (w0 : Nat) : WGraph V where
  adj u v w := G.adj u v w ∨ SameUndirEdge u v a b w w0
  symm u v w h := h.elim (fun hG => Or.inl (G.symm u v w hG))
                         (fun hs => Or.inr (sameUndirEdge_symm_left hs))

/-- Subgraph inclusion predicate. -/
def Subgraph {V : Type u} (F G : WGraph V) : Prop :=
  ∀ u v w, F.adj u v w → G.adj u v w

/-- Unrestricted connectivity path in `G`. -/
inductive Path {V : Type u} (G : WGraph V) : V → V → Prop where
  | nil (u : V) : Path G u u
  | cons {u v z : V} {w : Nat} : G.adj u v w → Path G v z → Path G u z

theorem Path.trans {V : Type u} {G : WGraph V} {u v z : V}
    (p : Path G u v) (q : Path G v z) : Path G u z := by
  induction p with
  | nil _ => exact q
  | cons hAdj _ ih => exact Path.cons hAdj (ih q)

theorem Path.symm {V : Type u} {G : WGraph V} {u v : V}
    (p : Path G u v) : Path G v u := by
  induction p with
  | nil x => exact Path.nil x
  | cons hAdj _ ih => exact Path.trans ih (Path.cons (G.symm _ _ _ hAdj) (Path.nil _))

theorem Path.mono {V : Type u} {F G : WGraph V} (hSub : Subgraph F G) {u v : V}
    (p : Path F u v) : Path G u v := by
  induction p with
  | nil x => exact Path.nil x
  | cons hAdj _ ih => exact Path.cons (hSub _ _ _ hAdj) ih

/-- Path whose every edge has weight `≥ b` (bottleneck lower bound, for survival-epoch Max-MSF). -/
inductive PathGe {V : Type u} (G : WGraph V) (b : Nat) : V → V → Prop where
  | nil (u : V) : PathGe G b u u
  | cons {u v z : V} {w : Nat} : G.adj u v w → b ≤ w → PathGe G b v z → PathGe G b u z

theorem PathGe.trans {V : Type u} {G : WGraph V} {b : Nat} {u v z : V}
    (p : PathGe G b u v) (q : PathGe G b v z) : PathGe G b u z := by
  induction p with
  | nil _ => exact q
  | cons hAdj hGe _ ih => exact PathGe.cons hAdj hGe (ih q)

theorem PathGe.symm {V : Type u} {G : WGraph V} {b : Nat} {u v : V}
    (p : PathGe G b u v) : PathGe G b v u := by
  induction p with
  | nil x => exact PathGe.nil x
  | cons hAdj hGe _ ih => exact PathGe.trans ih (PathGe.cons (G.symm _ _ _ hAdj) hGe (PathGe.nil _))

theorem PathGe.weaken {V : Type u} {G : WGraph V} {b1 b2 : Nat} (hb : b1 ≤ b2) {u v : V}
    (p : PathGe G b2 u v) : PathGe G b1 u v := by
  induction p with
  | nil x => exact PathGe.nil x
  | cons hAdj hGe _ ih => exact PathGe.cons hAdj (Nat.le_trans hb hGe) ih

theorem PathGe.mono {V : Type u} {F G : WGraph V} (hSub : Subgraph F G) {b : Nat} {u v : V}
    (p : PathGe F b u v) : PathGe G b u v := by
  induction p with
  | nil x => exact PathGe.nil x
  | cons hAdj hGe _ ih => exact PathGe.cons (hSub _ _ _ hAdj) hGe ih

theorem PathGe.toPath {V : Type u} {G : WGraph V} {b : Nat} {u v : V}
    (p : PathGe G b u v) : Path G u v := by
  induction p with
  | nil x => exact Path.nil x
  | cons hAdj _ _ ih => exact Path.cons hAdj ih

/-- Path whose every edge survives deletion up to epoch `t` (`t < epoch`). -/
def PathAbove {V : Type u} (G : WGraph V) (t : Nat) (u v : V) : Prop :=
  PathGe G (t + 1) u v

/-- Path whose every edge has rank `≤ r` (bottleneck upper bound, for derivation-rank Min-MSF). -/
inductive PathLe {V : Type u} (G : WGraph V) (r : Nat) : V → V → Prop where
  | nil (u : V) : PathLe G r u u
  | cons {u v z : V} {w : Nat} : G.adj u v w → w ≤ r → PathLe G r v z → PathLe G r u z

theorem PathLe.trans {V : Type u} {G : WGraph V} {r : Nat} {u v z : V}
    (p : PathLe G r u v) (q : PathLe G r v z) : PathLe G r u z := by
  induction p with
  | nil _ => exact q
  | cons hAdj hLe _ ih => exact PathLe.cons hAdj hLe (ih q)

theorem PathLe.symm {V : Type u} {G : WGraph V} {r : Nat} {u v : V}
    (p : PathLe G r u v) : PathLe G r v u := by
  induction p with
  | nil x => exact PathLe.nil x
  | cons hAdj hLe _ ih => exact PathLe.trans ih (PathLe.cons (G.symm _ _ _ hAdj) hLe (PathLe.nil _))

theorem PathLe.weaken {V : Type u} {G : WGraph V} {r1 r2 : Nat} (hr : r1 ≤ r2) {u v : V}
    (p : PathLe G r1 u v) : PathLe G r2 u v := by
  induction p with
  | nil x => exact PathLe.nil x
  | cons hAdj hLe _ ih => exact PathLe.cons hAdj (Nat.le_trans hLe hr) ih

theorem PathLe.mono {V : Type u} {F G : WGraph V} (hSub : Subgraph F G) {r : Nat} {u v : V}
    (p : PathLe F r u v) : PathLe G r u v := by
  induction p with
  | nil x => exact PathLe.nil x
  | cons hAdj hLe _ ih => exact PathLe.cons (hSub _ _ _ hAdj) hLe ih

theorem PathLe.toPath {V : Type u} {G : WGraph V} {r : Nat} {u v : V}
    (p : PathLe G r u v) : Path G u v := by
  induction p with
  | nil x => exact Path.nil x
  | cons hAdj _ _ ih => exact Path.cons hAdj ih

/-- Path whose every edge has rank strictly `< k` (used in Phase-1 `rank < maxRank` check). -/
inductive PathLt {V : Type u} (G : WGraph V) (k : Nat) : V → V → Prop where
  | nil (u : V) : PathLt G k u u
  | cons {u v z : V} {w : Nat} : G.adj u v w → w < k → PathLt G k v z → PathLt G k u z

theorem PathLt.trans {V : Type u} {G : WGraph V} {k : Nat} {u v z : V}
    (p : PathLt G k u v) (q : PathLt G k v z) : PathLt G k u z := by
  induction p with
  | nil _ => exact q
  | cons hAdj hLt _ ih => exact PathLt.cons hAdj hLt (ih q)

theorem PathLt.mono {V : Type u} {F G : WGraph V} (hSub : Subgraph F G) {k : Nat} {u v : V}
    (p : PathLt F k u v) : PathLt G k u v := by
  induction p with
  | nil x => exact PathLt.nil x
  | cons hAdj hLt _ ih => exact PathLt.cons (hSub _ _ _ hAdj) hLt ih

theorem PathLe.toPathLt {V : Type u} {G : WGraph V} {r k : Nat} (hrk : r < k) {u v : V}
    (p : PathLe G r u v) : PathLt G k u v := by
  induction p with
  | nil x => exact PathLt.nil x
  | cons hAdj hLe _ ih => exact PathLt.cons hAdj (Nat.lt_of_le_of_lt hLe hrk) ih

/-- Forest acyclicity: every edge in `F` is a bridge (no alternative path exists when removed). -/
def Acyclic {V : Type u} (F : WGraph V) : Prop :=
  ∀ u v w, F.adj u v w → ¬ Path (removeEdge F u v w) u v

/-- Max-MSF Cycle Property (death-epoch / survival formulation):
    `F ⊆ G` and every edge `(u, v, w)` of `G` has a path in `F` whose edges all have weight `≥ w`
    (equivalently, any non-tree edge has weight `≤` every edge on its fundamental cycle in `F`). -/
def IsMaxMSF {V : Type u} (G F : WGraph V) : Prop :=
  Subgraph F G ∧ ∀ u v w, G.adj u v w → PathGe F w u v

/-- Min-Rank MSF Cycle Property (derivation-rank formulation matching `connForest`):
    `F ⊆ G` and every edge `(u, v, r)` of `G` has a path in `F` whose edges all have rank `≤ r`
    (equivalently, any non-tree edge has rank `≥` every edge on its fundamental cycle in `F`). -/
def IsMinMSF {V : Type u} (G F : WGraph V) : Prop :=
  Subgraph F G ∧ ∀ u v r, G.adj u v r → PathLe F r u v

/--
  Theorem T2a (`msf_survival_bottleneck_iff`):
  If `F` satisfies the Max-MSF cycle property on `G`, then for all vertices `u, v` and all
  bottleneck bounds `b` (hence all deletion thresholds `t`, taking `b = t + 1`),
  there exists a path of bottleneck `≥ b` in `G` iff there exists one in `F`.
-/
theorem msf_bottleneck_ge_iff {V : Type u} (G F : WGraph V) (hMSF : IsMaxMSF G F)
    (b : Nat) (u v : V) :
    PathGe G b u v ↔ PathGe F b u v := by
  constructor
  · intro hp
    induction hp with
    | nil x => exact PathGe.nil x
    | cons hAdj hGe _ ih =>
        have hF : PathGe F _ _ _ := hMSF.2 _ _ _ hAdj
        exact PathGe.trans (PathGe.weaken hGe hF) ih
  · intro hp
    exact PathGe.mono hMSF.1 hp

theorem msf_survival_bottleneck_iff {V : Type u} (G F : WGraph V) (hMSF : IsMaxMSF G F)
    (t : Nat) (u v : V) :
    PathAbove G t u v ↔ PathAbove F t u v :=
  msf_bottleneck_ge_iff G F hMSF (t + 1) u v

/--
  Theorem T2b (`msf_rank_bottleneck_iff`):
  Order-dual Min-Rank MSF Bottleneck Optimality (generalizing Z3 T2 to unbounded graphs):
  If `F` satisfies the Min-Rank MSF cycle property on `G`, then for all vertices `u, v`
  and all rank thresholds `k`, `PathLt G k u v ↔ PathLt F k u v` (and `PathLe G r u v ↔ PathLe F r u v`).
-/
theorem msf_bottleneck_le_iff {V : Type u} (G F : WGraph V) (hMSF : IsMinMSF G F)
    (r : Nat) (u v : V) :
    PathLe G r u v ↔ PathLe F r u v := by
  constructor
  · intro hp
    induction hp with
    | nil x => exact PathLe.nil x
    | cons hAdj hLe _ ih =>
        have hF : PathLe F _ _ _ := hMSF.2 _ _ _ hAdj
        exact PathLe.trans (PathLe.weaken hLe hF) ih
  · intro hp
    exact PathLe.mono hMSF.1 hp

theorem msf_rank_bottleneck_iff {V : Type u} (G F : WGraph V) (hMSF : IsMinMSF G F)
    (k : Nat) (u v : V) :
    PathLt G k u v ↔ PathLt F k u v := by
  constructor
  · intro hp
    induction hp with
    | nil x => exact PathLt.nil x
    | cons hAdj hLt _ ih =>
        have hF : PathLe F _ _ _ := hMSF.2 _ _ _ hAdj
        exact PathLt.trans (PathLe.toPathLt hLt hF) ih
  · intro hp
    exact PathLt.mono hMSF.1 hp

/-- Constructive path decomposition across an added bridge edge `(a, b, w0)` (zero axioms). -/
theorem path_addEdge_split {V : Type u} (G : WGraph V) (a b : V) (w0 : Nat) :
    ∀ {u v : V}, Path (addEdge G a b w0) u v →
      Path G u v ∨
      (Path G u a ∧ Path G b v) ∨
      (Path G u b ∧ Path G a v) := by
  intro u v hp
  induction hp with
  | nil x => exact Or.inl (Path.nil x)
  | cons hAdj _ ih =>
      cases ih with
      | inl hTail =>
          cases hAdj with
          | inl hG => exact Or.inl (Path.cons hG hTail)
          | inr hNew =>
              rcases hNew with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact Or.inr (Or.inl ⟨Path.nil _, hTail⟩)
              · exact Or.inr (Or.inr ⟨Path.nil _, hTail⟩)
      | inr hSplit =>
          cases hSplit with
          | inl hAB =>
              cases hAdj with
              | inl hG => exact Or.inr (Or.inl ⟨Path.cons hG hAB.1, hAB.2⟩)
              | inr hNew =>
                  rcases hNew with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                  · exact Or.inr (Or.inl ⟨Path.nil _, hAB.2⟩)
                  · exact Or.inl hAB.2
          | inr hBA =>
              cases hAdj with
              | inl hG => exact Or.inr (Or.inr ⟨Path.cons hG hBA.1, hBA.2⟩)
              | inr hNew =>
                  rcases hNew with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                  · exact Or.inl hBA.2
                  · exact Or.inr (Or.inr ⟨Path.nil _, hBA.2⟩)

/--
  Theorem T2c (`relink_preserves_acyclic`):
  Cutting a forest edge leaves an acyclic forest `F'`, and re-linking two disconnected
  components (`¬ Path F' a b`) via ANY crossing bridge `(a, b, w0)` preserves acyclicity
  without creating any cycle (zero axioms, arbitrary vertex universe `V`).
-/
theorem removeEdge_preserves_acyclic {V : Type u} (F : WGraph V) (a b : V) (w0 : Nat)
    (hAc : Acyclic F) : Acyclic (removeEdge F a b w0) := by
  intro u v w hAdj hLoop
  apply hAc u v w hAdj.1
  have hSub : Subgraph (removeEdge (removeEdge F a b w0) u v w) (removeEdge F u v w) :=
    fun _ _ _ hx => ⟨hx.1.1, hx.2⟩
  exact Path.mono hSub hLoop

theorem relink_preserves_acyclic {V : Type u} (F' : WGraph V) (a b : V) (w0 : Nat)
    (hAc : Acyclic F') (hDisconn : ¬ Path F' a b) :
    Acyclic (addEdge F' a b w0) := by
  intro u v w hAdj hLoop
  cases hAdj with
  | inr hNew =>
      -- Removing the newly added edge leaves a subgraph of `F'`, contradicting `¬ Path F' a b`.
      have hSub : Subgraph (removeEdge (addEdge F' a b w0) u v w) F' := by
        intro x y wx hx
        cases hx.1 with
        | inl hF' => exact hF'
        | inr hSame =>
            exfalso
            exact hx.2 (sameUndirEdge_trans_eq hSame (by
              rcases hNew with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩))
      have hPathF' : Path F' u v := Path.mono hSub hLoop
      rcases hNew with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hDisconn hPathF'
      · exact hDisconn (Path.symm hPathF')
  | inl hOld =>
      -- Removing an existing edge `(u, v, w)` from `addEdge F' a b w0` sits inside
      -- `addEdge (removeEdge F' u v w) a b w0`.
      have hSub : Subgraph (removeEdge (addEdge F' a b w0) u v w)
                           (addEdge (removeEdge F' u v w) a b w0) := by
        intro x y wx hx
        cases hx.1 with
        | inl hF' => exact Or.inl ⟨hF', hx.2⟩
        | inr hSame => exact Or.inr hSame
      have hSplit := path_addEdge_split (removeEdge F' u v w) a b w0 (Path.mono hSub hLoop)
      have hDropSub : Subgraph (removeEdge F' u v w) F' := fun _ _ _ h => h.1
      cases hSplit with
      | inl hDirect =>
          exact hAc u v w hOld hDirect
      | inr hCross =>
          cases hCross with
          | inl hUA_BV =>
              have hAU : Path F' a u := Path.symm (Path.mono hDropSub hUA_BV.1)
              have hVB : Path F' v b := Path.symm (Path.mono hDropSub hUA_BV.2)
              exact hDisconn (Path.trans hAU (Path.cons hOld hVB))
          | inr hUB_AV =>
              have hAV : Path F' a v := Path.mono hDropSub hUB_AV.2
              have hUB : Path F' u b := Path.mono hDropSub hUB_AV.1
              exact hDisconn (Path.trans hAV (Path.cons (F'.symm _ _ _ hOld) hUB))

/-- Decidable split of a `PathGe` walk across a removed edge `(x, y, w_del)`. -/
theorem pathGe_split_removeEdge {V : Type u} [DecidableEq V]
    (F : WGraph V) (x y : V) (w_del b : Nat) :
    ∀ {u v : V}, PathGe F b u v →
      PathGe (removeEdge F x y w_del) b u v ∨
      (b ≤ w_del ∧ PathGe (removeEdge F x y w_del) b u x ∧ PathGe (removeEdge F x y w_del) b y v) ∨
      (b ≤ w_del ∧ PathGe (removeEdge F x y w_del) b u y ∧ PathGe (removeEdge F x y w_del) b x v) := by
  intro u v hp
  induction hp with
  | nil z => exact Or.inl (PathGe.nil z)
  | @cons u m z w hAdj hGe _ ih =>
      have hDec : SameUndirEdge u m x y w w_del ∨ ¬ SameUndirEdge u m x y w w_del := by
        by_cases hw : w = w_del
        · by_cases h1 : u = x ∧ m = y
          · exact Or.inl ⟨hw, Or.inl h1⟩
          · by_cases h2 : u = y ∧ m = x
            · exact Or.inl ⟨hw, Or.inr h2⟩
            · exact Or.inr (fun hs => hs.2.elim h1 h2)
        · exact Or.inr (fun hs => hw hs.1)
      cases hDec with
      | inr hNotDel =>
          have hKeep : (removeEdge F x y w_del).adj u m w := ⟨hAdj, hNotDel⟩
          cases ih with
          | inl hTail => exact Or.inl (PathGe.cons hKeep hGe hTail)
          | inr hSplit =>
              cases hSplit with
              | inl hXY => exact Or.inr (Or.inl ⟨hXY.1, PathGe.cons hKeep hGe hXY.2.1, hXY.2.2⟩)
              | inr hYX => exact Or.inr (Or.inr ⟨hYX.1, PathGe.cons hKeep hGe hYX.2.1, hYX.2.2⟩)
      | inl hIsDel =>
          rcases hIsDel with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · cases ih with
            | inl hTail => exact Or.inr (Or.inl ⟨hGe, PathGe.nil _, hTail⟩)
            | inr hSplit =>
                cases hSplit with
                | inl hXY => exact Or.inr (Or.inl ⟨hGe, PathGe.nil _, hXY.2.2⟩)
                | inr hYX => exact Or.inl hYX.2.2
          · cases ih with
            | inl hTail => exact Or.inr (Or.inr ⟨hGe, PathGe.nil _, hTail⟩)
            | inr hSplit =>
                cases hSplit with
                | inl hXY => exact Or.inl hXY.2.2
                | inr hYX => exact Or.inr (Or.inr ⟨hGe, PathGe.nil _, hYX.2.2⟩)

/--
  Theorem T2d (`msf_relink_preserves_max_msf`):
  Cutting tree edge `(x, y, w_del)` from an acyclic Max-MSF `F` of `G` (`G' = G \ {e_del}`,
  `F' = F \ {e_del}`) and re-linking on a highest-survival-epoch crossing bridge `(a, b, w_rep)`
  in `G'` preserves BOTH acyclicity (`Acyclic`) and the full Max-MSF Cycle Property (`IsMaxMSF G'`).
-/
theorem msf_relink_preserves_max_msf {V : Type u} [DecidableEq V]
    (G F : WGraph V) (x y a b : V) (w_del w_rep : Nat)
    (hMSF : IsMaxMSF G F) (hAc : Acyclic F)
    (hInF : F.adj x y w_del)
    (hRepInG' : (removeEdge G x y w_del).adj a b w_rep)
    (hRepCross : ¬ Path (removeEdge F x y w_del) a b)
    (hRepMax : ∀ p q w, (removeEdge G x y w_del).adj p q w →
      ¬ Path (removeEdge F x y w_del) p q → w ≤ w_rep) :
    let G' := removeEdge G x y w_del
    let F'' := addEdge (removeEdge F x y w_del) a b w_rep
    Acyclic F'' ∧ IsMaxMSF G' F'' := by
  intro G' F''
  let F' := removeEdge F x y w_del
  have hAcF' : Acyclic F' := removeEdge_preserves_acyclic F x y w_del hAc
  have hAcF'' : Acyclic F'' := relink_preserves_acyclic F' a b w_rep hAcF' hRepCross
  have hDisjXY : ¬ Path F' x y := hAc x y w_del hInF
  -- Decompose the F-path of the replacement edge `(a, b, w_rep)` across the cut `e_del`.
  have hRepF : PathGe F w_rep a b := hMSF.2 a b w_rep hRepInG'.1
  have hRepSplit := pathGe_split_removeEdge F x y w_del w_rep hRepF
  have hSubF'F'' : Subgraph F' F'' := fun _ _ _ h => Or.inl h
  have hBridgeAdj : F''.adj a b w_rep := Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  -- Build a `PathGe F'' w_rep x y` (connecting the two cut sides via the max-epoch bridge `(a, b, w_rep)`!).
  have hCutBridge : PathGe F'' w_rep x y := by
    cases hRepSplit with
    | inl hNoCut =>
        exact False.elim (hRepCross (PathGe.toPath hNoCut))
    | inr hCross =>
        cases hCross with
        | inl hAX_BY =>
            have hXA : PathGe F'' w_rep x a := PathGe.mono hSubF'F'' (PathGe.symm hAX_BY.2.1)
            have hBY : PathGe F'' w_rep b y := PathGe.mono hSubF'F'' (PathGe.symm hAX_BY.2.2)
            exact PathGe.trans hXA (PathGe.cons hBridgeAdj (Nat.le_refl _) hBY)
        | inr hAY_BX =>
            have hXB : PathGe F'' w_rep x b := PathGe.mono hSubF'F'' hAY_BX.2.2
            have hAY : PathGe F'' w_rep a y := PathGe.mono hSubF'F'' hAY_BX.2.1
            exact PathGe.trans hXB (PathGe.cons (F''.symm _ _ _ hBridgeAdj) (Nat.le_refl _) hAY)
  refine ⟨hAcF'', ?_, ?_⟩
  · -- Subgraph: `F'' ⊆ G'`
    intro u v w hAdj
    cases hAdj with
    | inl hF' => exact ⟨hMSF.1 u v w hF'.1, hF'.2⟩
    | inr hSame =>
        rcases hSame with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hRepInG'
        · exact G'.symm _ _ _ hRepInG'
  · -- Max-MSF Cycle Property on `G'`
    intro p q w hPQ
    have hPathF : PathGe F w p q := hMSF.2 p q w hPQ.1
    cases pathGe_split_removeEdge F x y w_del w hPathF with
    | inl hInF' =>
        exact PathGe.mono hSubF'F'' hInF'
    | inr hSplit =>
        cases hSplit with
        | inl hPX_YQ =>
            -- Since `p ~ x` and `y ~ q` in `F'`, `(p, q)` crosses the cut (otherwise `x ~ y` in `F'`).
            have hNotConn : ¬ Path F' p q := fun hConn =>
              hDisjXY (Path.trans (Path.symm (PathGe.toPath hPX_YQ.2.1))
                                  (Path.trans hConn (Path.symm (PathGe.toPath hPX_YQ.2.2))))
            have hwLe : w ≤ w_rep := hRepMax p q w hPQ hNotConn
            exact PathGe.trans (PathGe.mono hSubF'F'' hPX_YQ.2.1)
                  (PathGe.trans (PathGe.weaken hwLe hCutBridge)
                                (PathGe.mono hSubF'F'' hPX_YQ.2.2))
        | inr hPY_XQ =>
            have hNotConn : ¬ Path F' p q := fun hConn =>
              hDisjXY (Path.trans (PathGe.toPath hPY_XQ.2.2)
                                  (Path.trans (Path.symm hConn) (PathGe.toPath hPY_XQ.2.1)))
            have hwLe : w ≤ w_rep := hRepMax p q w hPQ hNotConn
            exact PathGe.trans (PathGe.mono hSubF'F'' hPY_XQ.2.1)
                  (PathGe.trans (PathGe.symm (PathGe.weaken hwLe hCutBridge))
                                (PathGe.mono hSubF'F'' hPY_XQ.2.2))

/-- Order-dual split of a `PathLe` walk across a removed edge `(x, y, r_del)`. -/
theorem pathLe_split_removeEdge {V : Type u} [DecidableEq V]
    (F : WGraph V) (x y : V) (r_del r : Nat) :
    ∀ {u v : V}, PathLe F r u v →
      PathLe (removeEdge F x y r_del) r u v ∨
      (r_del ≤ r ∧ PathLe (removeEdge F x y r_del) r u x ∧ PathLe (removeEdge F x y r_del) r y v) ∨
      (r_del ≤ r ∧ PathLe (removeEdge F x y r_del) r u y ∧ PathLe (removeEdge F x y r_del) r x v) := by
  intro u v hp
  induction hp with
  | nil z => exact Or.inl (PathLe.nil z)
  | @cons u m z w hAdj hLe _ ih =>
      have hDec : SameUndirEdge u m x y w r_del ∨ ¬ SameUndirEdge u m x y w r_del := by
        by_cases hw : w = r_del
        · by_cases h1 : u = x ∧ m = y
          · exact Or.inl ⟨hw, Or.inl h1⟩
          · by_cases h2 : u = y ∧ m = x
            · exact Or.inl ⟨hw, Or.inr h2⟩
            · exact Or.inr (fun hs => hs.2.elim h1 h2)
        · exact Or.inr (fun hs => hw hs.1)
      cases hDec with
      | inr hNotDel =>
          have hKeep : (removeEdge F x y r_del).adj u m w := ⟨hAdj, hNotDel⟩
          cases ih with
          | inl hTail => exact Or.inl (PathLe.cons hKeep hLe hTail)
          | inr hSplit =>
              cases hSplit with
              | inl hXY => exact Or.inr (Or.inl ⟨hXY.1, PathLe.cons hKeep hLe hXY.2.1, hXY.2.2⟩)
              | inr hYX => exact Or.inr (Or.inr ⟨hYX.1, PathLe.cons hKeep hLe hYX.2.1, hYX.2.2⟩)
      | inl hIsDel =>
          rcases hIsDel with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · cases ih with
            | inl hTail => exact Or.inr (Or.inl ⟨hLe, PathLe.nil _, hTail⟩)
            | inr hSplit =>
                cases hSplit with
                | inl hXY => exact Or.inr (Or.inl ⟨hLe, PathLe.nil _, hXY.2.2⟩)
                | inr hYX => exact Or.inl hYX.2.2
          · cases ih with
            | inl hTail => exact Or.inr (Or.inr ⟨hLe, PathLe.nil _, hTail⟩)
            | inr hSplit =>
                cases hSplit with
                | inl hXY => exact Or.inl hXY.2.2
                | inr hYX => exact Or.inr (Or.inr ⟨hLe, PathLe.nil _, hYX.2.2⟩)

/--
  Theorem T2e (`msf_relink_preserves_min_msf`):
  Order-dual Min-Rank MSF cut re-linking (exact formal model of `connForest.cutTreeEdge`
  zero-cascade swaps): re-linking on a minimum-rank crossing bridge preserves BOTH acyclicity
  and the full Min-Rank MSF Cycle Property!
-/
theorem msf_relink_preserves_min_msf {V : Type u} [DecidableEq V]
    (G F : WGraph V) (x y a b : V) (r_del r_rep : Nat)
    (hMSF : IsMinMSF G F) (hAc : Acyclic F)
    (hInF : F.adj x y r_del)
    (hRepInG' : (removeEdge G x y r_del).adj a b r_rep)
    (hRepCross : ¬ Path (removeEdge F x y r_del) a b)
    (hRepMin : ∀ p q r, (removeEdge G x y r_del).adj p q r →
      ¬ Path (removeEdge F x y r_del) p q → r_rep ≤ r) :
    let G' := removeEdge G x y r_del
    let F'' := addEdge (removeEdge F x y r_del) a b r_rep
    Acyclic F'' ∧ IsMinMSF G' F'' := by
  intro G' F''
  let F' := removeEdge F x y r_del
  have hAcF' : Acyclic F' := removeEdge_preserves_acyclic F x y r_del hAc
  have hAcF'' : Acyclic F'' := relink_preserves_acyclic F' a b r_rep hAcF' hRepCross
  have hDisjXY : ¬ Path F' x y := hAc x y r_del hInF
  have hRepF : PathLe F r_rep a b := hMSF.2 a b r_rep hRepInG'.1
  have hRepSplit := pathLe_split_removeEdge F x y r_del r_rep hRepF
  have hSubF'F'' : Subgraph F' F'' := fun _ _ _ h => Or.inl h
  have hBridgeAdj : F''.adj a b r_rep := Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hCutBridge : PathLe F'' r_rep x y := by
    cases hRepSplit with
    | inl hNoCut => exact False.elim (hRepCross (PathLe.toPath hNoCut))
    | inr hCross =>
        cases hCross with
        | inl hAX_BY =>
            have hXA : PathLe F'' r_rep x a := PathLe.mono hSubF'F'' (PathLe.symm hAX_BY.2.1)
            have hBY : PathLe F'' r_rep b y := PathLe.mono hSubF'F'' (PathLe.symm hAX_BY.2.2)
            exact PathLe.trans hXA (PathLe.cons hBridgeAdj (Nat.le_refl _) hBY)
        | inr hAY_BX =>
            have hXB : PathLe F'' r_rep x b := PathLe.mono hSubF'F'' hAY_BX.2.2
            have hAY : PathLe F'' r_rep a y := PathLe.mono hSubF'F'' hAY_BX.2.1
            exact PathLe.trans hXB (PathLe.cons (F''.symm _ _ _ hBridgeAdj) (Nat.le_refl _) hAY)
  refine ⟨hAcF'', ?_, ?_⟩
  · intro u v w hAdj
    cases hAdj with
    | inl hF' => exact ⟨hMSF.1 u v w hF'.1, hF'.2⟩
    | inr hSame =>
        rcases hSame with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hRepInG'
        · exact G'.symm _ _ _ hRepInG'
  · intro p q r hPQ
    have hPathF : PathLe F r p q := hMSF.2 p q r hPQ.1
    cases pathLe_split_removeEdge F x y r_del r hPathF with
    | inl hInF' => exact PathLe.mono hSubF'F'' hInF'
    | inr hSplit =>
        cases hSplit with
        | inl hPX_YQ =>
            have hNotConn : ¬ Path F' p q := fun hConn =>
              hDisjXY (Path.trans (Path.symm (PathLe.toPath hPX_YQ.2.1))
                                  (Path.trans hConn (Path.symm (PathLe.toPath hPX_YQ.2.2))))
            have hrGe : r_rep ≤ r := hRepMin p q r hPQ hNotConn
            exact PathLe.trans (PathLe.mono hSubF'F'' hPX_YQ.2.1)
                  (PathLe.trans (PathLe.weaken hrGe hCutBridge)
                                (PathLe.mono hSubF'F'' hPX_YQ.2.2))
        | inr hPY_XQ =>
            have hNotConn : ¬ Path F' p q := fun hConn =>
              hDisjXY (Path.trans (PathLe.toPath hPY_XQ.2.2)
                                  (Path.trans (Path.symm hConn) (PathLe.toPath hPY_XQ.2.1)))
            have hrGe : r_rep ≤ r := hRepMin p q r hPQ hNotConn
            exact PathLe.trans (PathLe.mono hSubF'F'' hPY_XQ.2.1)
                  (PathLe.trans (PathLe.symm (PathLe.weaken hrGe hCutBridge))
                                (PathLe.mono hSubF'F'' hPY_XQ.2.2))

-- =============================================================================
-- Theorem T3: Universal DRed-CC Knaster-Tarski Sandwich Theorem
-- =============================================================================

/-- Abstract partial order structure (pure Init, zero Mathlib dependency). -/
structure Poset (D : Type u) where
  le          : D → D → Prop
  le_refl     : ∀ x, le x x
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_trans    : ∀ x y z, le x y → le y z → le x z

/-- `S_star` is the least fixpoint of `T` in `P`. -/
def IsLeastFixpoint {D : Type u} (P : Poset D) (T : D → D) (S_star : D) : Prop :=
  T S_star = S_star ∧ ∀ Y, T Y = Y → P.le S_star Y

/-- `S2` is the least fixpoint of `T` above lower bound `S1` in `P`. -/
def IsLeastFixpointAbove {D : Type u} (P : Poset D) (T : D → D) (S1 S2 : D) : Prop :=
  T S2 = S2 ∧ P.le S1 S2 ∧ ∀ Y, T Y = Y → P.le S1 Y → P.le S2 Y

/--
  Theorem T3 (`dred_cc_sandwich`):
  For ANY partial order `P`, ANY operator `T`, least fixpoint `S_star`,
  and ANY Phase-1 lower approximation `S1 ≤ S_star`, the Phase-2/3 least fixpoint
  `S2` above `S1` is IDENTICAL to the from-scratch least fixpoint `S_star`.
-/
theorem dred_cc_sandwich {D : Type u} (P : Poset D) (T : D → D)
    (S_star S1 S2 : D)
    (hStar : IsLeastFixpoint P T S_star)
    (hSound : P.le S1 S_star)
    (hSat : IsLeastFixpointAbove P T S1 S2) :
    S2 = S_star := by
  have hS2_le_Star : P.le S2 S_star := hSat.2.2 S_star hStar.1 hSound
  have hStar_le_S2 : P.le S_star S2 := hStar.2 S2 hSat.1
  exact P.le_antisymm S2 S_star hS2_le_Star hStar_le_S2

/-- One-step immediate consequence operator `T_step` on predicate sets `α → Prop`. -/
def ImmediateConsequence {α : Type u} (Base : α → Prop) (Rule : List α → α → Prop)
    (S : α → Prop) : α → Prop :=
  fun x => Base x ∨ ∃ ws : List α, Rule ws x ∧ ∀ w, w ∈ ws → S w

theorem derivable_is_fixpoint {α : Type u} (Base : α → Prop) (Rule : List α → α → Prop) :
    ∀ x, ImmediateConsequence Base Rule (Derivable Base Rule) x ↔ Derivable Base Rule x := by
  intro x
  constructor
  · intro h
    cases h with
    | inl hb => exact Derivable.base hb
    | inr hw =>
        rcases hw with ⟨ws, hr, hp⟩
        exact Derivable.step hr hp
  · intro hd
    cases hd with
    | base hb => exact Or.inl hb
    | step hr hp => exact Or.inr ⟨_, hr, hp⟩

theorem derivable_le_any_closed {α : Type u} (Base : α → Prop) (Rule : List α → α → Prop)
    (Y : α → Prop) (hClosed : ∀ x, ImmediateConsequence Base Rule Y x → Y x) :
    ∀ x, Derivable Base Rule x → Y x := by
  intro x hd
  induction hd with
  | base hb => exact hClosed _ (Or.inl hb)
  | step hr _ ih => exact hClosed _ (Or.inr ⟨_, hr, ih⟩)

/--
  Combined Decremental Exactness Corollary (zero axioms — no `propext`/`funext` required):
  If Phase 1 leaves `S1` satisfying `RankSupported Base Rule S1 rank`, and Phase 2/3
  computes `S2` as a closed set above `S1` minimal among all closed sets above `S1`,
  then `S2` agrees point-for-point with the from-scratch least fixpoint `Derivable Base Rule`.
-/
theorem decremental_exactness_pointwise {α : Type u}
    (Base : α → Prop) (Rule : List α → α → Prop)
    (S1 S2 : α → Prop) (rank : α → Nat)
    (hPhase1 : RankSupported Base Rule S1 rank)
    (hS2_closed : ∀ x, ImmediateConsequence Base Rule S2 x → S2 x)
    (hS2_minimal_above : ∀ Y : α → Prop,
        (∀ x, ImmediateConsequence Base Rule Y x → Y x) →
        (∀ x, S1 x → Y x) →
        (∀ x, S2 x → Y x)) :
    ∀ x, S2 x ↔ Derivable Base Rule x := by
  have hS1_sub_Der : ∀ x, S1 x → Derivable Base Rule x :=
    well_founded_no_ghosts Base Rule S1 rank hPhase1
  have hDer_closed : ∀ x, ImmediateConsequence Base Rule (Derivable Base Rule) x → Derivable Base Rule x :=
    fun x h => (derivable_is_fixpoint Base Rule x).mp h
  intro x
  constructor
  · intro hxS2
    exact hS2_minimal_above (Derivable Base Rule) hDer_closed hS1_sub_Der x hxS2
  · intro hxDer
    exact derivable_le_any_closed Base Rule S2 hS2_closed x hxDer

-- =============================================================================
-- Theorem T4: Decremental Proof-Path Acyclicity & Equality Interpreter Soundness
-- =============================================================================

/-- Duplicate-free list predicate (pure Init, zero Mathlib dependency). -/
inductive NoDup {α : Type u} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

/-- Concrete surviving walk in `G` after deleting all edges with `epoch ≤ t` (every edge has `t < ep`). -/
inductive WalkAbove {V : Type u} (G : WGraph V) (t : Nat) : V → V → Type u where
  | nil (u : V) : WalkAbove G t u u
  | cons {u v z : V} {ep : Nat} :
      G.adj u v ep → t < ep → WalkAbove G t v z → WalkAbove G t u z

/-- Full vertex sequence visited by a surviving walk (start vertex through end vertex). -/
def WalkAbove.vertices {V : Type u} {G : WGraph V} {t : Nat} :
    {u v : V} → WalkAbove G t u v → List V
  | _, _, .nil u => [u]
  | _, _, .cons (u := u) _ _ rest => u :: rest.vertices

theorem WalkAbove.start_mem_vertices {V : Type u} {G : WGraph V} {t : Nat}
    {u v : V} (w : WalkAbove G t u v) : u ∈ w.vertices := by
  cases w with
  | nil _ => exact List.Mem.head _
  | cons _ _ _ => exact List.Mem.head _

theorem WalkAbove.end_mem_vertices {V : Type u} {G : WGraph V} {t : Nat}
    {u v : V} (w : WalkAbove G t u v) : v ∈ w.vertices := by
  induction w with
  | nil _ => exact List.Mem.head _
  | cons _ _ _ ih => exact List.Mem.tail _ ih

/-- Every edge traversed by `WalkAbove G t u v` is active (`t < ep`) and belongs to `G`. -/
def WalkAbove.edges {V : Type u} {G : WGraph V} {t : Nat} :
    {u v : V} → WalkAbove G t u v → List (V × V × Nat)
  | _, _, .nil _ => []
  | _, _, .cons (u := u) (v := v) (ep := ep) _ _ rest => (u, v, ep) :: rest.edges

theorem WalkAbove.all_edges_active {V : Type u} {G : WGraph V} {t : Nat}
    {u v : V} (w : WalkAbove G t u v) :
    ∀ e, e ∈ w.edges → G.adj e.1 e.2.1 e.2.2 ∧ t < e.2.2 := by
  induction w with
  | nil _ =>
      intro e he
      cases he
  | cons hAdj hGt _ ih =>
      intro e he
      cases he with
      | head => exact ⟨hAdj, hGt⟩
      | tail _ hMem => exact ih e hMem

/-- Slice a cycle-free walk starting at a vertex `a` known to lie on it. -/
def WalkAbove.dropUntil {V : Type u} [DecidableEq V] {G : WGraph V} {t : Nat} :
    {u v : V} → (a : V) → (w : WalkAbove G t u v) → a ∈ w.vertices → NoDup w.vertices →
    { sw : WalkAbove G t a v // NoDup sw.vertices }
  | u, _, a, .nil _, hMem, hND => by
      have hEq : a = u := by
        cases hMem with
        | head => rfl
        | tail _ hEmpty => cases hEmpty
      subst hEq
      exact ⟨.nil a, hND⟩
  | u, _, a, .cons hAdj hGt rest, hMem, hND =>
      if hEq : u = a then
        by subst hEq; exact ⟨.cons hAdj hGt rest, hND⟩
      else by
        have hMemRest : a ∈ rest.vertices := by
          cases hMem with
          | head => exact False.elim (hEq rfl)
          | tail _ hR => exact hR
        have hNDRest : NoDup rest.vertices := by
          cases hND with
          | cons _ hR => exact hR
        exact WalkAbove.dropUntil a rest hMemRest hNDRest

/-- Constructive decidable list membership (zero `propext`). -/
def memDec {V : Type u} [DecidableEq V] (x : V) : (l : List V) → Decidable (x ∈ l)
  | [] => isFalse (fun h => by cases h)
  | y :: ys =>
      if h : x = y then
        isTrue (by subst h; exact List.Mem.head ys)
      else
        match memDec x ys with
        | isTrue ht => isTrue (List.Mem.tail y ht)
        | isFalse hf => isFalse (fun hm => by
            cases hm with
            | head => exact h rfl
            | tail _ hTail => exact hf hTail)

/-- Constructive loop erasure: converts any surviving walk into a cycle-free (`NoDup`) simple walk
    retaining strictly active (`t < epoch`) edges. -/
def eraseLoops {V : Type u} [DecidableEq V] {G : WGraph V} {t : Nat} :
    {u v : V} → WalkAbove G t u v → { sw : WalkAbove G t u v // NoDup sw.vertices }
  | _, _, .nil u =>
      ⟨.nil u, NoDup.cons (fun h => by cases h) NoDup.nil⟩
  | u, _, .cons hAdj hGt rest =>
      let ⟨sw, hND⟩ := eraseLoops rest
      match memDec u sw.vertices with
      | isTrue hMem => WalkAbove.dropUntil u sw hMem hND
      | isFalse hMem => ⟨.cons hAdj hGt sw, NoDup.cons hMem hND⟩

/-- Any walk avoiding vertex `x` (`x ∉ w.vertices`) also avoids every edge incident to `x`. -/
theorem WalkAbove.toPath_avoiding {V : Type u} {G : WGraph V} {t : Nat}
    (x y : V) (w0 : Nat) :
    ∀ {u v : V} (w : WalkAbove G t u v), x ∉ w.vertices →
      Path (removeEdge G x y w0) u v := by
  intro u v w hNotMem
  induction w with
  | nil z => exact Path.nil z
  | @cons a b z ep hAdj _ rest ih =>
      have hNeA : a ≠ x := fun hEq => hNotMem (by subst hEq; exact List.Mem.head _)
      have hNotRest : x ∉ rest.vertices := fun hIn => hNotMem (List.Mem.tail _ hIn)
      have hNeB : b ≠ x := fun hEq => hNotRest (by subst hEq; exact WalkAbove.start_mem_vertices rest)
      have hNotSame : ¬ SameUndirEdge a b x y ep w0 := by
        intro hs
        rcases hs.2 with ⟨hAX, _⟩ | ⟨_, hBX⟩
        · exact hNeA hAX
        · exact hNeB hBX
      exact Path.cons ⟨hAdj, hNotSame⟩ (ih hNotRest)

/-- Simple-edge weight uniqueness in a forest (each undirected forest edge carries one epoch). -/
def UniqueEdgeEpoch {V : Type u} (F : WGraph V) : Prop :=
  ∀ u v w1 w2, F.adj u v w1 → F.adj u v w2 → w1 = w2

/--
  Theorem T4a (`forest_simple_walk_unique`):
  In an acyclic spanning forest `F` with unique edge epochs, any two cycle-free (`NoDup`)
  surviving walks between `u` and `v` are IDENTICAL (`w1 = w2`).
-/
theorem forest_simple_walk_unique {V : Type u} [DecidableEq V]
    (F : WGraph V) (t : Nat)
    (hAc : Acyclic F) (hUniq : UniqueEdgeEpoch F) :
    ∀ {u v : V} (w1 w2 : WalkAbove F t u v),
      NoDup w1.vertices → NoDup w2.vertices → w1 = w2 := by
  intro u v w1
  induction w1 with
  | nil u =>
      intro w2 _ hND2
      cases w2 with
      | nil _ => rfl
      | cons _ _ rest =>
          cases hND2 with
          | cons hNotIn _ =>
              exact False.elim (hNotIn (WalkAbove.end_mem_vertices rest))
  | @cons u m1 v ep1 hAdj1 hGt1 rest1 ih =>
      intro w2 hND1 hND2
      cases hND1 with
      | cons hUnotRest1 hNDRest1 =>
          cases w2 with
          | nil _ =>
              exact False.elim (hUnotRest1 (WalkAbove.end_mem_vertices rest1))
          | @cons _ m2 _ ep2 hAdj2 hGt2 rest2 =>
              cases hND2 with
              | cons hUnotRest2 hNDRest2 =>
                  have hEqM : m1 = m2 := by
                    by_cases hm : m1 = m2
                    · exact hm
                    · exfalso
                      -- Both `rest1` (m1 ~> v) and `rest2` (m2 ~> v) avoid `u`, so neither uses `(u, m1, ep1)`.
                      have p1 : Path (removeEdge F u m1 ep1) m1 v :=
                        WalkAbove.toPath_avoiding u m1 ep1 rest1 hUnotRest1
                      have p2 : Path (removeEdge F u m1 ep1) m2 v :=
                        WalkAbove.toPath_avoiding u m1 ep1 rest2 hUnotRest2
                      -- Also `(u, m2, ep2)` is distinct from `(u, m1, ep1)` because `m1 ≠ m2` (and `u ≠ m1`).
                      have hUneqM1 : u ≠ m1 := fun hEq =>
                        hUnotRest1 (by subst hEq; exact WalkAbove.start_mem_vertices rest1)
                      have hStep2 : (removeEdge F u m1 ep1).adj u m2 ep2 := by
                        refine ⟨hAdj2, fun hs => ?_⟩
                        rcases hs.2 with ⟨_, hM2M1⟩ | ⟨hUM1, _⟩
                        · exact hm hM2M1.symm
                        · exact hUneqM1 hUM1
                      have hLoop : Path (removeEdge F u m1 ep1) u m1 :=
                        Path.cons hStep2 (Path.trans p2 (Path.symm p1))
                      exact hAc u m1 ep1 hAdj1 hLoop
                  subst hEqM
                  have hEqEp : ep1 = ep2 := hUniq u m1 ep1 ep2 hAdj1 hAdj2
                  subst hEqEp
                  have hRestEq : rest1 = rest2 := ih rest2 hNDRest1 hNDRest2
                  subst hRestEq
                  rfl

/-- Concrete equality proof term language matching DRed-CC v2's `ProofDAG` & Lean emitter. -/
inductive ProofStep (Term : Type u) where
  | refl (a : Term) : ProofStep Term
  | axiomEdge (a b : Term) (epoch : Nat) : ProofStep Term
  | symm (p : ProofStep Term) : ProofStep Term
  | trans (p q : ProofStep Term) : ProofStep Term
  | congr1 (op : Nat) (a b : Term) (child : ProofStep Term) : ProofStep Term
  | congr2 (op : Nat) (a1 a2 b1 b2 : Term) (c1 c2 : ProofStep Term) : ProofStep Term

/-- Zero-ghost active-epoch audit: EVERY leaf axiom edge in `p` has `t < epoch`
    (strictly survives deletion up to epoch `t`, never citing a retracted edge). -/
def ProofStep.AllActive {Term : Type u} (t : Nat) : ProofStep Term → Prop
  | .refl _ => True
  | .axiomEdge _ _ ep => t < ep
  | .symm p => p.AllActive t
  | .trans p q => p.AllActive t ∧ q.AllActive t
  | .congr1 _ _ _ c => c.AllActive t
  | .congr2 _ _ _ _ _ c1 c2 => c1.AllActive t ∧ c2.AllActive t

/-- Structural validity of a `ProofStep` against an edge relation `Hyps` and unary/binary term constructors. -/
def ProofStep.Valid {Term : Type u}
    (Hyps : Term → Term → Nat → Prop)
    (app1 : Nat → Term → Term)
    (app2 : Nat → Term → Term → Term) :
    ProofStep Term → Term → Term → Prop
  | .refl a, l, r => l = a ∧ r = a
  | .axiomEdge a b ep, l, r => l = a ∧ r = b ∧ Hyps a b ep
  | .symm p, l, r => p.Valid Hyps app1 app2 r l
  | .trans p q, l, r => ∃ m, p.Valid Hyps app1 app2 l m ∧ q.Valid Hyps app1 app2 m r
  | .congr1 op a b c, l, r => l = app1 op a ∧ r = app1 op b ∧ c.Valid Hyps app1 app2 a b
  | .congr2 op a1 a2 b1 b2 c1 c2, l, r =>
      l = app2 op a1 a2 ∧ r = app2 op b1 b2 ∧
      c1.Valid Hyps app1 app2 a1 b1 ∧ c2.Valid Hyps app1 app2 a2 b2

/--
  Theorem T4b (`proofStep_eval_sound`):
  Equality Interpreter Soundness: for ANY semantic carrier `α`, term interpreter `eval : Term → α`,
  and constructor interpretations `f1`, `f2`, if every **active** (`t < ep`) hypothesis holds in the
  model (`∀ a b ep, t < ep → Hyps a b ep → eval a = eval b`) — WITHOUT assuming ANY retracted edge
  with `ep ≤ t` — then every valid active proof `p` (`p.AllActive t`) soundly proves `eval lhs = eval rhs`.
-/
theorem proofStep_eval_sound {Term : Type u} {α : Type v}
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
      eval lhs = eval rhs := by
  intro p
  induction p with
  | refl a =>
      intro lhs rhs hVal _
      rcases hVal with ⟨rfl, rfl⟩
      rfl
  | axiomEdge a b ep =>
      intro lhs rhs hVal hAct
      rcases hVal with ⟨rfl, rfl, hHyp⟩
      exact hActiveSound _ _ ep hAct hHyp
  | symm p ih =>
      intro lhs rhs hVal hAct
      exact Eq.symm (ih rhs lhs hVal hAct)
  | trans p q ihp ihq =>
      intro lhs rhs hVal hAct
      rcases hVal with ⟨m, hVp, hVq⟩
      exact Eq.trans (ihp lhs m hVp hAct.1) (ihq m rhs hVq hAct.2)
  | congr1 op a b c ih =>
      intro lhs rhs hVal hAct
      rcases hVal with ⟨rfl, rfl, hVc⟩
      rw [hApp1 op a, hApp1 op b]
      exact congrArg (f1 op) (ih a b hVc hAct)
  | congr2 op a1 a2 b1 b2 c1 c2 ih1 ih2 =>
      intro lhs rhs hVal hAct
      rcases hVal with ⟨rfl, rfl, hV1, hV2⟩
      rw [hApp2 op a1 a2, hApp2 op b1 b2]
      exact congr (congrArg (f2 op) (ih1 a1 b1 hV1 hAct.1)) (ih2 a2 b2 hV2 hAct.2)

/-- Compile a surviving forest walk directly into a concrete `ProofStep` chain. -/
def walkToProof {Term : Type u} {F : WGraph Term} {t : Nat} :
    {u v : Term} → WalkAbove F t u v → ProofStep Term
  | _, _, .nil u => .refl u
  | _, _, .cons (u := u) (v := v) (ep := ep) _ _ rest =>
      .trans (.axiomEdge u v ep) (walkToProof rest)

theorem walkToProof_allActive {Term : Type u} {F : WGraph Term} {t : Nat}
    {u v : Term} (w : WalkAbove F t u v) :
    (walkToProof w).AllActive t := by
  induction w with
  | nil _ => trivial
  | cons _ hGt _ ih => exact ⟨hGt, ih⟩

theorem walkToProof_valid {Term : Type u} {F : WGraph Term} {t : Nat}
    (app1 : Nat → Term → Term) (app2 : Nat → Term → Term → Term)
    {u v : Term} (w : WalkAbove F t u v) :
    (walkToProof w).Valid F.adj app1 app2 u v := by
  induction w with
  | nil _ => exact ⟨rfl, rfl⟩
  | @cons a b z ep hAdj _ rest ih =>
      exact ⟨b, ⟨rfl, rfl, hAdj⟩, ih⟩

/--
  Theorem T4c (`extract_surviving_forest_proof`):
  End-to-end Decremental Proof Extraction & Soundness Theorem:
  Given an acyclic spanning forest `F` with unique edge epochs and any surviving walk
  `w : WalkAbove F t u v` after deleting all edges with `epoch ≤ t`, `eraseLoops w` produces
  the UNIQUE cycle-free (`NoDup`) forest path `sp` between `u` and `v`, every edge on `sp` is
  active (`t < ep`), and `walkToProof sp` soundly derives `eval u = eval v` from ONLY active
  (`t < ep`) forest hypotheses (zero retracted/ghost edges).
-/
theorem extract_surviving_forest_proof {Term : Type u} {α : Type v} [DecidableEq Term]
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
    eval u = eval v := by
  intro sp
  have hND : NoDup sp.vertices := (eraseLoops w).2
  refine ⟨hND, ?_, WalkAbove.all_edges_active sp, walkToProof_allActive sp, ?_⟩
  · intro sp' hND'
    exact forest_simple_walk_unique F t hAc hUniq sp' sp hND' hND
  · exact proofStep_eval_sound F.adj app1 app2 eval f1 f2 hApp1 hApp2 t hActiveSound
      (walkToProof sp) u v (walkToProof_valid app1 app2 sp) (walkToProof_allActive sp)

-- =============================================================================
-- SECTION 5: Theorem T6 — Strictly-Superior Decremental Cost Extraction &
--            Synthesized Zero-Ghost Proof Soundness (DRed-Extract)
-- =============================================================================

/-- Concrete finite expression trees (leaves, unary, and binary applications)
    extracted from an e-graph. -/
inductive ExtractExpr (Op : Type u) (Leaf : Type v) where
  | leaf (l : Leaf) : ExtractExpr Op Leaf
  | app1 (op : Op) (e : ExtractExpr Op Leaf) : ExtractExpr Op Leaf
  | app2 (op : Op) (e1 e2 : ExtractExpr Op Leaf) : ExtractExpr Op Leaf

/-- Monotone, strictly-superior tree-cost specification matching DRed-Extract's `CostFunc` contract. -/
structure CostSpec (Op : Type u) (Leaf : Type v) where
  leafCost : Leaf → Nat
  comb1 : Op → Nat → Nat
  comb2 : Op → Nat → Nat → Nat
  mono1 : ∀ op a b, a ≤ b → comb1 op a ≤ comb1 op b
  mono2 : ∀ op a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → comb2 op a1 b1 ≤ comb2 op a2 b2
  strictSup1 : ∀ op a, a < comb1 op a
  strictSup2 : ∀ op a b, a < comb2 op a b ∧ b < comb2 op a b

/-- Evaluate the monotone tree cost of an extracted expression. -/
def exprCost {Op : Type u} {Leaf : Type v} (cs : CostSpec Op Leaf) : ExtractExpr Op Leaf → Nat
  | .leaf l => cs.leafCost l
  | .app1 op e => cs.comb1 op (exprCost cs e)
  | .app2 op e1 e2 => cs.comb2 op (exprCost cs e1) (exprCost cs e2)

/-- Surviving active e-graph hyperedges over e-classes `C`. -/
structure ActiveEGraph (C : Type u) (Op : Type v) (Leaf : Type w) where
  hasLeaf : C → Leaf → Prop
  hasApp1 : C → Op → C → Prop
  hasApp2 : C → Op → C → C → Prop

/-- Inductive finite-tree derivability of expression `e` inside surviving e-class `c`. -/
inductive DerivesClass {C : Type u} {Op : Type v} {Leaf : Type w}
    (G : ActiveEGraph C Op Leaf) : C → ExtractExpr Op Leaf → Prop where
  | leaf {c : C} {l : Leaf} (h : G.hasLeaf c l) : DerivesClass G c (.leaf l)
  | app1 {c d : C} {op : Op} {e : ExtractExpr Op Leaf}
      (h : G.hasApp1 c op d) (he : DerivesClass G d e) :
      DerivesClass G c (.app1 op e)
  | app2 {c d1 d2 : C} {op : Op} {e1 e2 : ExtractExpr Op Leaf}
      (h : G.hasApp2 c op d1 d2)
      (he1 : DerivesClass G d1 e1) (he2 : DerivesClass G d2 e2) :
      DerivesClass G c (.app2 op e1 e2)

/-- Witness support invariant after Phase-1 invalidation + Phase-2/3 Knuth-Dijkstra:
    every finite cost `some k` is justified by an active e-node whose children have finite cost. -/
def CostSupported {C : Type u} {Op : Type v} {Leaf : Type w}
    (G : ActiveEGraph C Op Leaf) (cs : CostSpec Op Leaf) (cost : C → Option Nat) : Prop :=
  ∀ c k, cost c = some k →
    (∃ l, G.hasLeaf c l ∧ cs.leafCost l = k) ∨
    (∃ op d k1, G.hasApp1 c op d ∧ cost d = some k1 ∧ cs.comb1 op k1 = k) ∨
    (∃ op d1 d2 k1 k2, G.hasApp2 c op d1 d2 ∧
      cost d1 = some k1 ∧ cost d2 = some k2 ∧ cs.comb2 op k1 k2 = k)

/-- `OptionLe opt n` asserts `opt` is finite `some k` with `k ≤ n` (`none` represents `InfCost`). -/
def OptionLe : Option Nat → Nat → Prop
  | some k, n => k ≤ n
  | none, _ => False

/-- Local optimality closure invariant (Knuth-Dijkstra termination / `Extractor.CheckInvariants`):
    no surviving active e-node can yield a strictly lower cost than its class's recorded `cost`. -/
def CostClosed {C : Type u} {Op : Type v} {Leaf : Type w}
    (G : ActiveEGraph C Op Leaf) (cs : CostSpec Op Leaf) (cost : C → Option Nat) : Prop :=
  (∀ c l, G.hasLeaf c l → OptionLe (cost c) (cs.leafCost l)) ∧
  (∀ c op d k1, G.hasApp1 c op d → cost d = some k1 → OptionLe (cost c) (cs.comb1 op k1)) ∧
  (∀ c op d1 d2 k1 k2, G.hasApp2 c op d1 d2 →
    cost d1 = some k1 → cost d2 = some k2 → OptionLe (cost c) (cs.comb2 op k1 k2))

private theorem strict_superior_no_ghost_costs_aux {C : Type u} {Op : Type v} {Leaf : Type w}
    (G : ActiveEGraph C Op Leaf) (cs : CostSpec Op Leaf) (cost : C → Option Nat)
    (hSup : CostSupported G cs cost) :
    ∀ n c k, k ≤ n → cost c = some k →
      ∃ e : ExtractExpr Op Leaf, DerivesClass G c e ∧ exprCost cs e = k := by
  intro n
  induction n with
  | zero =>
      intro c k hk hEq
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      rcases hSup c 0 hEq with hLeaf | hApp1 | hApp2
      · rcases hLeaf with ⟨l, hL, hC⟩
        exact ⟨.leaf l, .leaf hL, hC⟩
      · rcases hApp1 with ⟨op, d, k1, _, _, hComb⟩
        have hLt : k1 < 0 := hComb ▸ cs.strictSup1 op k1
        exact False.elim (Nat.not_lt_zero k1 hLt)
      · rcases hApp2 with ⟨op, d1, d2, k1, k2, _, _, _, hComb⟩
        have hLt : k1 < 0 := hComb ▸ (cs.strictSup2 op k1 k2).1
        exact False.elim (Nat.not_lt_zero k1 hLt)
  | succ m ih =>
      intro c k hk hEq
      rcases hSup c k hEq with hLeaf | hApp1 | hApp2
      · rcases hLeaf with ⟨l, hL, hC⟩
        exact ⟨.leaf l, .leaf hL, hC⟩
      · rcases hApp1 with ⟨op, d, k1, hE, hD, hComb⟩
        have hLt : k1 < k := hComb ▸ cs.strictSup1 op k1
        have hLeM : k1 ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hk)
        rcases ih d k1 hLeM hD with ⟨e1, hDer1, hCost1⟩
        refine ⟨.app1 op e1, .app1 hE hDer1, ?_⟩
        show cs.comb1 op (exprCost cs e1) = k
        rw [hCost1]
        exact hComb
      · rcases hApp2 with ⟨op, d1, d2, k1, k2, hE, hD1, hD2, hComb⟩
        have hSupPair := cs.strictSup2 op k1 k2
        have hLt1 : k1 < k := hComb ▸ hSupPair.1
        have hLt2 : k2 < k := hComb ▸ hSupPair.2
        have hLe1 : k1 ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt1 hk)
        have hLe2 : k2 ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt2 hk)
        rcases ih d1 k1 hLe1 hD1 with ⟨e1, hDer1, hCost1⟩
        rcases ih d2 k2 hLe2 hD2 with ⟨e2, hDer2, hCost2⟩
        refine ⟨.app2 op e1 e2, .app2 hE hDer1 hDer2, ?_⟩
        show cs.comb2 op (exprCost cs e1) (exprCost cs e2) = k
        rw [hCost1, hCost2]
        exact hComb

/--
  Theorem T6a (`strict_superior_no_ghost_costs`):
  Well-Foundedness & Zero Ghost Cost Cycles: under any strictly superior `CostSpec`,
  every locally supported finite cost assignment `cost c = some k` is backed by a concrete,
  finite, acyclic expression tree `e` derivable strictly from surviving active e-nodes with
  `exprCost cs e = k`. Self-supporting cyclic e-classes cannot sustain ghost finite costs.
-/
theorem strict_superior_no_ghost_costs {C : Type u} {Op : Type v} {Leaf : Type w}
    (G : ActiveEGraph C Op Leaf) (cs : CostSpec Op Leaf) (cost : C → Option Nat)
    (hSup : CostSupported G cs cost) :
    ∀ c k, cost c = some k →
      ∃ e : ExtractExpr Op Leaf, DerivesClass G c e ∧ exprCost cs e = k := by
  intro c k hEq
  exact strict_superior_no_ghost_costs_aux G cs cost hSup k c k (Nat.le_refl k) hEq

/--
  Theorem T6b (`knuth_fixpoint_globally_optimal`):
  Global Optimality of Local Closure: if `cost` is locally closed (`CostClosed G cs cost`),
  then for EVERY surviving derivable expression tree `e` in class `c`, `cost c` is finite
  and bounded above by `exprCost cs e` (`∃ k, cost c = some k ∧ k ≤ exprCost cs e`).
-/
theorem knuth_fixpoint_globally_optimal {C : Type u} {Op : Type v} {Leaf : Type w}
    (G : ActiveEGraph C Op Leaf) (cs : CostSpec Op Leaf) (cost : C → Option Nat)
    (hClosed : CostClosed G cs cost) :
    ∀ {c : C} {e : ExtractExpr Op Leaf},
      DerivesClass G c e →
      ∃ k, cost c = some k ∧ k ≤ exprCost cs e := by
  intro c e hDer
  induction hDer with
  | @leaf c l hL =>
      have hOpt := hClosed.1 c l hL
      cases hC : cost c with
      | none =>
          rw [hC] at hOpt
          exact False.elim hOpt
      | some k =>
          rw [hC] at hOpt
          exact ⟨k, rfl, hOpt⟩
  | @app1 c d op e1 hE _ ih =>
      rcases ih with ⟨k1, hD, hLe1⟩
      have hOpt := hClosed.2.1 c op d k1 hE hD
      cases hC : cost c with
      | none =>
          rw [hC] at hOpt
          exact False.elim hOpt
      | some k =>
          rw [hC] at hOpt
          exact ⟨k, rfl, Nat.le_trans hOpt (cs.mono1 op k1 (exprCost cs e1) hLe1)⟩
  | @app2 c d1 d2 op e1 e2 hE _ _ ih1 ih2 =>
      rcases ih1 with ⟨k1, hD1, hLe1⟩
      rcases ih2 with ⟨k2, hD2, hLe2⟩
      have hOpt := hClosed.2.2 c op d1 d2 k1 k2 hE hD1 hD2
      cases hC : cost c with
      | none =>
          rw [hC] at hOpt
          exact False.elim hOpt
      | some k =>
          rw [hC] at hOpt
          exact ⟨k, rfl, Nat.le_trans hOpt (cs.mono2 op k1 (exprCost cs e1) k2 (exprCost cs e2) hLe1 hLe2)⟩

/--
  Theorem T6c (`dred_extract_exact_optimum`):
  Exact Characterization of DRed-Extract: any cost assignment `cost` satisfying both
  `CostSupported` and `CostClosed` on the surviving e-graph `G` is uniquely exact:
  1. Every finite `cost c = some k` is attained by a concrete surviving expression `e*`
     and is a global lower bound on ALL surviving expressions in class `c`.
  2. Every `cost c = none` (`InfCost`) proves NO finite expression is derivable in `c`.
-/
theorem dred_extract_exact_optimum {C : Type u} {Op : Type v} {Leaf : Type w}
    (G : ActiveEGraph C Op Leaf) (cs : CostSpec Op Leaf) (cost : C → Option Nat)
    (hSup : CostSupported G cs cost)
    (hClosed : CostClosed G cs cost) :
    (∀ c k, cost c = some k →
      (∃ eStar, DerivesClass G c eStar ∧ exprCost cs eStar = k) ∧
      (∀ e, DerivesClass G c e → k ≤ exprCost cs e)) ∧
    (∀ c, cost c = none → ¬ ∃ e, DerivesClass G c e) := by
  refine ⟨?_, ?_⟩
  · intro c k hEq
    refine ⟨strict_superior_no_ghost_costs G cs cost hSup c k hEq, ?_⟩
    intro e hDer
    rcases knuth_fixpoint_globally_optimal G cs cost hClosed hDer with ⟨k', hEq', hLe⟩
    rw [hEq] at hEq'
    cases hEq'
    exact hLe
  · intro c hNone hEx
    rcases hEx with ⟨e, hDer⟩
    rcases knuth_fixpoint_globally_optimal G cs cost hClosed hDer with ⟨k, hEq, _⟩
    rw [hNone] at hEq
    cases hEq

/-- Embed a synthesized `ExtractExpr` directly into the concrete `Term` universe
    (modeling read-only `synth_*` terms inside `ProofDAG` without mutating `Engine`). -/
def embedExtractExpr {Term : Type u} {Leaf : Type v}
    (mkLeaf : Leaf → Term)
    (app1 : Nat → Term → Term)
    (app2 : Nat → Term → Term → Term) :
    ExtractExpr Nat Leaf → Term
  | .leaf l => mkLeaf l
  | .app1 op e => app1 op (embedExtractExpr mkLeaf app1 app2 e)
  | .app2 op e1 e2 => app2 op (embedExtractExpr mkLeaf app1 app2 e1) (embedExtractExpr mkLeaf app1 app2 e2)

/-- Recursive extraction witness matching `Extractor.ExplainExtraction`: each step chains a
    surviving MSF walk (`orig = bestNode`) with recursive synthesized child extraction witnesses. -/
inductive ExtractWitness {Term : Type u} {Leaf : Type v}
    (F : WGraph Term) (t : Nat)
    (mkLeaf : Leaf → Term)
    (app1 : Nat → Term → Term)
    (app2 : Nat → Term → Term → Term) :
    Term → ExtractExpr Nat Leaf → Type (max u v) where
  | leaf {orig : Term} (l : Leaf)
      (w : WalkAbove F t orig (mkLeaf l)) :
      ExtractWitness F t mkLeaf app1 app2 orig (.leaf l)
  | app1 {orig c1 : Term} (op : Nat) {e1 : ExtractExpr Nat Leaf}
      (w : WalkAbove F t orig (app1 op c1))
      (sub1 : ExtractWitness F t mkLeaf app1 app2 c1 e1) :
      ExtractWitness F t mkLeaf app1 app2 orig (.app1 op e1)
  | app2 {orig c1 c2 : Term} (op : Nat) {e1 e2 : ExtractExpr Nat Leaf}
      (w : WalkAbove F t orig (app2 op c1 c2))
      (sub1 : ExtractWitness F t mkLeaf app1 app2 c1 e1)
      (sub2 : ExtractWitness F t mkLeaf app1 app2 c2 e2) :
      ExtractWitness F t mkLeaf app1 app2 orig (.app2 op e1 e2)

/-- Compile an `ExtractWitness` directly into a concrete `ProofStep Term` proving
    `orig = embedExtractExpr mkLeaf app1 app2 e` using only surviving MSF edges and congruence. -/
def compileExtractProof {Term : Type u} {Leaf : Type v}
    {F : WGraph Term} {t : Nat}
    {mkLeaf : Leaf → Term}
    {app1 : Nat → Term → Term}
    {app2 : Nat → Term → Term → Term} :
    {orig : Term} → {e : ExtractExpr Nat Leaf} →
    ExtractWitness F t mkLeaf app1 app2 orig e → ProofStep Term
  | _, _, .leaf _ w => walkToProof w
  | _, _, .app1 (c1 := c1) (e1 := e1) op w sub1 =>
      .trans (walkToProof w)
        (.congr1 op c1 (embedExtractExpr mkLeaf app1 app2 e1) (compileExtractProof sub1))
  | _, _, .app2 (c1 := c1) (c2 := c2) (e1 := e1) (e2 := e2) op w sub1 sub2 =>
      .trans (walkToProof w)
        (.congr2 op c1 c2
          (embedExtractExpr mkLeaf app1 app2 e1)
          (embedExtractExpr mkLeaf app1 app2 e2)
          (compileExtractProof sub1)
          (compileExtractProof sub2))

theorem compileExtractProof_allActive {Term : Type u} {Leaf : Type v}
    {F : WGraph Term} {t : Nat}
    {mkLeaf : Leaf → Term}
    {app1 : Nat → Term → Term}
    {app2 : Nat → Term → Term → Term}
    {orig : Term} {e : ExtractExpr Nat Leaf}
    (ew : ExtractWitness F t mkLeaf app1 app2 orig e) :
    (compileExtractProof ew).AllActive t := by
  induction ew with
  | leaf _ w => exact walkToProof_allActive w
  | app1 _ w _ ih1 => exact ⟨walkToProof_allActive w, ih1⟩
  | app2 _ w _ _ ih1 ih2 => exact ⟨walkToProof_allActive w, ih1, ih2⟩

theorem compileExtractProof_valid {Term : Type u} {Leaf : Type v}
    {F : WGraph Term} {t : Nat}
    {mkLeaf : Leaf → Term}
    {app1 : Nat → Term → Term}
    {app2 : Nat → Term → Term → Term}
    {orig : Term} {e : ExtractExpr Nat Leaf}
    (ew : ExtractWitness F t mkLeaf app1 app2 orig e) :
    (compileExtractProof ew).Valid F.adj app1 app2 orig (embedExtractExpr mkLeaf app1 app2 e) := by
  induction ew with
  | leaf _ w => exact walkToProof_valid app1 app2 w
  | @app1 orig c1 op e1 w _ ih1 =>
      exact ⟨app1 op c1, walkToProof_valid app1 app2 w, rfl, rfl, ih1⟩
  | @app2 orig c1 c2 op e1 e2 w _ _ ih1 ih2 =>
      exact ⟨app2 op c1 c2, walkToProof_valid app1 app2 w, rfl, rfl, ih1, ih2⟩

/--
  Theorem T6d (`explain_extraction_synth_sound`):
  End-to-End Synthesized Proof-Carrying Extraction Soundness:
  For ANY surviving extraction witness `ew` (even when the synthesized extracted tree
  `embedExtractExpr mkLeaf app1 app2 e` was never interned in the e-graph), `compileExtractProof ew`
  cites strictly active (`t < ep`) forest edges (zero ghost axioms) and soundly proves
  `eval orig = eval (embedExtractExpr mkLeaf app1 app2 e)` over ANY semantic model `α`.
-/
theorem explain_extraction_synth_sound {Term : Type u} {Leaf : Type v} {α : Type w}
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
    eval orig = eval (embedExtractExpr mkLeaf app1 app2 e) := by
  have hAct := compileExtractProof_allActive ew
  have hVal := compileExtractProof_valid ew
  refine ⟨hAct, hVal, ?_⟩
  exact proofStep_eval_sound F.adj app1 app2 eval f1 f2 hApp1 hApp2 t hActiveSound
    (compileExtractProof ew) orig (embedExtractExpr mkLeaf app1 app2 e) hVal hAct

-- =============================================================================
-- SECTION 6: Theorem T7 — DRed-TMS 2-Pass Stratified Negation Exactness
-- =============================================================================

/-- Converged Stratum-0 monotone state over an arbitrary universe `α` of targets
    (modeling e-class quotiented `active_conjecture` / `published_record` support
    and monotone `settled` / `record_beaten` defeaters from `DRed-CC`). -/
structure Stratum0State (α : Type u) where
  supported : α → Bool
  defeated  : α → Bool

/-- Deterministic Pass-2 stratified evaluation (`active(x) := supported(x) && !defeated(x)`),
    matching `cmd/dred-tms` Stratum-1 rules (`conjecture_open` and `record_unbeaten`)
    with strictly zero Stratum-1 self-dependency. -/
def evalStratum1 {α : Type u} (S0 : Stratum0State α) (x : α) : Bool :=
  S0.supported x && !(S0.defeated x)

/-- A Stratum-1 Boolean model `m` satisfies the guarded stratified TMS rule over fixed
    Stratum-0 state `S0` iff `m x = true ↔ S0.supported x = true ∧ S0.defeated x = false`. -/
def SatisfiesTms {α : Type u} (S0 : Stratum0State α) (m : α → Bool) : Prop :=
  ∀ x, m x = true ↔ S0.supported x = true ∧ S0.defeated x = false

/-- `evalStratum1 S0` constructively satisfies the guarded stratified TMS specification. -/
theorem evalStratum1_satisfies {α : Type u} (S0 : Stratum0State α) :
    SatisfiesTms S0 (evalStratum1 S0) := by
  intro x
  unfold evalStratum1
  cases hs : S0.supported x <;> cases hd : S0.defeated x
  · constructor
    · intro h; cases h
    · intro h; cases h.1
  · constructor
    · intro h; cases h
    · intro h; cases h.1
  · constructor
    · intro _; exact ⟨rfl, rfl⟩
    · intro _; rfl
  · constructor
    · intro h; cases h
    · intro h; cases h.2

/--
  Theorem T7a (`tms_stratified_eval_unique`):
  Uniqueness of the Stratum-1 Stratified Model: for ANY fixed Stratum-0 state `S0` and any
  two Stratum-1 models `m1, m2` satisfying the guarded rule
  `active(x) ↔ supported(x, S0) ∧ ¬defeated(x, S0)` (zero Stratum-1 self-dependency),
  `m1` and `m2` agree point-for-point (`∀ x, m1 x = m2 x`).
-/
theorem tms_stratified_eval_unique {α : Type u} (S0 : Stratum0State α)
    (m1 m2 : α → Bool)
    (h1 : SatisfiesTms S0 m1) (h2 : SatisfiesTms S0 m2) :
    ∀ x, m1 x = m2 x := by
  intro x
  cases hm1 : m1 x <;> cases hm2 : m2 x
  · rfl
  · have hTrue : m1 x = true := (h1 x).mpr ((h2 x).mp hm2)
    rw [hm1] at hTrue
    cases hTrue
  · have hTrue : m2 x = true := (h2 x).mpr ((h1 x).mp hm1)
    rw [hm2] at hTrue
    cases hTrue
  · rfl

/--
  Theorem T7b (`tms_retract_defeater_restores`):
  Anti-Monotonicity in Defeaters: if target `x` remains supported in Stratum-0 while retracting
  a defeater transitions `defeated(x, S0) = true` to `defeated(x, S0') = false`, then
  Pass-2 Stratum-1 evaluation cleanly transitions `evalStratum1` from `false` to `true`
  (refuting naive monotone-only incremental Stratum-1 updates).
-/
theorem tms_retract_defeater_restores {α : Type u}
    (S0 S0' : Stratum0State α) (x : α)
    (hSup0 : S0.supported x = true)
    (hDef0 : S0.defeated x = true)
    (hSup1 : S0'.supported x = true)
    (hDef1 : S0'.defeated x = false) :
    evalStratum1 S0 x = false ∧ evalStratum1 S0' x = true := by
  unfold evalStratum1
  rw [hSup0, hDef0, hSup1, hDef1]
  exact ⟨rfl, rfl⟩

/--
  Theorem T7c (`tms_retract_support_evicts`):
  Zero-Ghost Support Eviction: retracting the sole Stratum-0 support (`supported(x, S0') = false`)
  forces `evalStratum1 S0' x = false` regardless of defeater state.
-/
theorem tms_retract_support_evicts {α : Type u}
    (S0' : Stratum0State α) (x : α)
    (hNoSup : S0'.supported x = false) :
    evalStratum1 S0' x = false := by
  unfold evalStratum1
  rw [hNoSup]
  rfl

/-- Boolean readout reflection linking a Stratum-0 Boolean indicator `b : α → Bool`
    to a propositional Stratum-0 fixpoint predicate `P : α → Prop`. -/
def ReflectsPred {α : Type u} (b : α → Bool) (P : α → Prop) : Prop :=
  ∀ x, b x = true ↔ P x

private theorem bool_eq_of_iff {b1 b2 : Bool} (h : b1 = true ↔ b2 = true) : b1 = b2 := by
  cases b1 <;> cases b2
  · rfl
  · cases h.mpr rfl
  · cases h.mp rfl
  · rfl

/--
  Theorem T7d (`tms_incremental_rebuild_exact`):
  End-to-End 2-Pass Stratified TMS Exactness vs. `RebuildFromBase`:
  Combining DRed-CC Stratum-0 decremental exactness (Theorems T1 + T3, yielding pointwise
  equivalence of both incremental support and incremental monotone defeaters against
  from-scratch `Derivable`) with fresh Pass-2 Stratum-1 evaluation yields pointwise equality
  `evalStratum1 S0_inc x = evalStratum1 S0_reb x` against full `RebuildFromBase`.
-/
theorem tms_incremental_rebuild_exact {α : Type u}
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
    ∀ x, evalStratum1 S0_inc x = evalStratum1 S0_reb x := by
  have hSupExact : ∀ x, SupS2 x ↔ Derivable BaseSup RuleSup x :=
    decremental_exactness_pointwise BaseSup RuleSup SupS1 SupS2 rankSup hSupP1 hSupClosed hSupMin
  have hDefExact : ∀ x, DefS2 x ↔ Derivable BaseDef RuleDef x :=
    decremental_exactness_pointwise BaseDef RuleDef DefS1 DefS2 rankDef hDefP1 hDefClosed hDefMin
  intro x
  have hSupBool : S0_inc.supported x = S0_reb.supported x :=
    bool_eq_of_iff
      ⟨fun h => (hRebSup x).mpr ((hSupExact x).mp ((hIncSup x).mp h)),
       fun h => (hIncSup x).mpr ((hSupExact x).mpr ((hRebSup x).mp h))⟩
  have hDefBool : S0_inc.defeated x = S0_reb.defeated x :=
    bool_eq_of_iff
      ⟨fun h => (hRebDef x).mpr ((hDefExact x).mp ((hIncDef x).mp h)),
       fun h => (hIncDef x).mpr ((hDefExact x).mpr ((hRebDef x).mp h))⟩
  unfold evalStratum1
  rw [hSupBool, hDefBool]

end DecrementalEgglog

-- =============================================================================
-- Axiom Audit: verify ZERO `sorryAx` and ZERO custom/classical axioms!
-- =============================================================================
#print axioms DecrementalEgglog.well_founded_no_ghosts
#print axioms DecrementalEgglog.msf_survival_bottleneck_iff
#print axioms DecrementalEgglog.msf_rank_bottleneck_iff
#print axioms DecrementalEgglog.relink_preserves_acyclic
#print axioms DecrementalEgglog.msf_relink_preserves_max_msf
#print axioms DecrementalEgglog.msf_relink_preserves_min_msf
#print axioms DecrementalEgglog.dred_cc_sandwich
#print axioms DecrementalEgglog.decremental_exactness_pointwise
#print axioms DecrementalEgglog.forest_simple_walk_unique
#print axioms DecrementalEgglog.proofStep_eval_sound
#print axioms DecrementalEgglog.extract_surviving_forest_proof
#print axioms DecrementalEgglog.strict_superior_no_ghost_costs
#print axioms DecrementalEgglog.knuth_fixpoint_globally_optimal
#print axioms DecrementalEgglog.dred_extract_exact_optimum
#print axioms DecrementalEgglog.explain_extraction_synth_sound
#print axioms DecrementalEgglog.tms_stratified_eval_unique
#print axioms DecrementalEgglog.tms_retract_defeater_restores
#print axioms DecrementalEgglog.tms_retract_support_evicts
#print axioms DecrementalEgglog.tms_incremental_rebuild_exact
