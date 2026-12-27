/-
  VerifyAxioms.EclearGoldenVectors — Literally Zero-Axiom Pure Executable Eclear
  B-Hypergraph Golden Vector Oracle (`arXiv:2612.04180`, Lean 4.37.0 Pure-Init,
  `permitted_axioms = []`, 0 `partial`, 0 `sorry`, 0 `propext`, 0 `Classical.choice`,
  0 `Quot.sound`).

  Emits deterministic LF JSON (`../artifacts/eclear_golden_vectors.json`) containing
  64 canonical B-hypergraph removable-cycle pruning cases across 8 categories (8 each):
    1. Acyclic DAGs
    2. Self-loops
    3. 2-cycles (pure, single-escape, topological choice freedom, root back-edge)
    4. 3-cycles & k-cycles
    5. Mutual cycles with productive escape & local-dead cascades
    6. Root-context-dead cycles & ancestor dominators / multi-child cut-sets
    7. Disconnected dead islands & dangling child classes
    8. Cost invariance & algebraic/arithmetic cyclic e-graphs
-/
import Spec.EclearSpec

open Spec.EclearSpec

namespace VerifyAxioms.EclearGoldenVectors

-- =============================================================================
-- 0. Literally Zero-Axiom Total ASCII String & JSON Utilities
-- =============================================================================

private def strBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def concatBytes : List String → List UInt8
  | [] => []
  | s :: rest => strBytes s ++ concatBytes rest

private def strConcat (xs : List String) : String :=
  String.ofList ((concatBytes xs).map Char.ofUInt8)

private def intersperseStr (sep : String) : List String → List String
  | [] => []
  | x :: rest =>
      match rest with
      | [] => [x]
      | _ :: _ => x :: sep :: intersperseStr sep rest

private def strJoin (sep : String) (xs : List String) : String :=
  strConcat (intersperseStr sep xs)

private def digitChar : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

private def natToCharsAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | f + 1, n, acc =>
      let d := digitChar (n % 10)
      if n < 10 then d :: acc
      else natToCharsAux f (n / 10) (d :: acc)

private def natToStr (n : Nat) : String :=
  String.ofList (natToCharsAux (n + 1) n [])

private def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

private def jsonStr (s : String) : String :=
  strConcat ["\"", s, "\""]

private def jsonNatList (xs : List Nat) : String :=
  strConcat ["[", strJoin ", " (xs.map natToStr), "]"]

private def jsonEdge (e : HyperEdge) : String :=
  strConcat
    [ "{\"id\": ", natToStr e.id
    , ", \"head\": ", natToStr e.head
    , ", \"children\": ", jsonNatList e.children
    , ", \"weight\": ", natToStr e.weight
    , "}"
    ]

-- =============================================================================
-- 1. Canonical 64-Case Eclear Benchmark & Edge-Case Corpus
-- =============================================================================

structure EclearGoldenCase where
  name     : String
  category : String
  root     : Nat
  edges    : List HyperEdge

private def mkE (id head : Nat) (children : List Nat) (weight : Nat := 1) : HyperEdge :=
  { id := id, head := head, children := children, weight := weight }

def canonicalCases : List EclearGoldenCase :=
  -- Category 1: Acyclic DAGs (8 cases)
  [ { name := "acyclic_01_single_leaf", category := "acyclic_dag", root := 0
      edges := [mkE 0 0 [] 1] }
  , { name := "acyclic_02_chain_depth3", category := "acyclic_dag", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [3] 1, mkE 3 3 [] 1] }
  , { name := "acyclic_03_diamond_shared", category := "acyclic_dag", root := 0
      edges := [mkE 0 0 [1, 2] 1, mkE 1 1 [3] 1, mkE 2 2 [3] 1, mkE 3 3 [] 2] }
  , { name := "acyclic_04_multi_choice_dag", category := "acyclic_dag", root := 0
      edges := [mkE 0 0 [1, 2] 2, mkE 1 0 [3] 5, mkE 2 1 [] 1, mkE 3 2 [] 1, mkE 4 3 [] 1] }
  , { name := "acyclic_05_arity4_wide", category := "acyclic_dag", root := 0
      edges := [mkE 0 0 [1, 2, 3, 4] 3, mkE 1 1 [] 1, mkE 2 2 [] 2, mkE 3 3 [] 3, mkE 4 4 [] 4] }
  , { name := "acyclic_06_duplicate_children", category := "acyclic_dag", root := 0
      edges := [mkE 0 0 [1, 1] 1, mkE 1 1 [2, 2] 1, mkE 2 2 [] 1] }
  , { name := "acyclic_07_empty_graph", category := "acyclic_dag", root := 0
      edges := [] }
  , { name := "acyclic_08_root_missing", category := "acyclic_dag", root := 7
      edges := [mkE 0 0 [1] 1, mkE 1 1 [] 1] }

  -- Category 2: Self-loops (8 cases)
  , { name := "selfloop_01_root_with_leaf", category := "self_loop", root := 0
      edges := [mkE 0 0 [] 1, mkE 1 0 [0] 1] }
  , { name := "selfloop_02_root_only_selfloop", category := "self_loop", root := 0
      edges := [mkE 0 0 [0] 1] }
  , { name := "selfloop_03_child_selfloop_with_leaf", category := "self_loop", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [] 1, mkE 2 1 [1] 1] }
  , { name := "selfloop_04_child_selfloop_no_escape", category := "self_loop", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [1] 1] }
  , { name := "selfloop_05_binary_with_self_arg", category := "self_loop", root := 0
      edges := [mkE 0 0 [] 1, mkE 1 0 [0, 1] 1, mkE 2 1 [] 1] }
  , { name := "selfloop_06_multi_selfloops_same_class", category := "self_loop", root := 0
      edges := [mkE 0 0 [] 2, mkE 1 0 [0] 1, mkE 2 0 [0, 0] 1, mkE 3 0 [1] 1, mkE 4 1 [] 1] }
  , { name := "selfloop_07_deep_dag_selfloop", category := "self_loop", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [] 1, mkE 3 2 [2] 1, mkE 4 1 [1, 2] 1] }
  , { name := "selfloop_08_unreachable_selfloop", category := "self_loop", root := 0
      edges := [mkE 0 0 [] 1, mkE 1 5 [5] 1, mkE 2 5 [] 1] }

  -- Category 3: 2-cycles (8 cases)
  , { name := "cycle2_01_pure_nonproductive", category := "cycle_2", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [0] 1] }
  , { name := "cycle2_02_root_escape_only", category := "cycle_2", root := 0
      edges := [mkE 0 0 [] 1, mkE 1 0 [1] 1, mkE 2 1 [0] 1] }
  , { name := "cycle2_03_child_escape_only", category := "cycle_2", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [] 1, mkE 2 1 [0] 1] }
  , { name := "cycle2_04_two_escapes_tcf_under_root", category := "cycle_2", root := 0
      edges := [mkE 0 0 [1, 2] 1, mkE 1 1 [] 1, mkE 2 1 [2] 1, mkE 3 2 [] 1, mkE 4 2 [1] 1] }
  , { name := "cycle2_05_both_leaves_root_backedge", category := "cycle_2", root := 0
      edges := [mkE 0 0 [] 2, mkE 1 0 [1] 1, mkE 2 1 [] 1, mkE 3 1 [0] 1] }
  , { name := "cycle2_06_behind_bridge_no_escape", category := "cycle_2", root := 0
      edges := [mkE 0 0 [] 3, mkE 1 0 [1] 1, mkE 2 1 [2] 1, mkE 3 2 [1] 1] }
  , { name := "cycle2_07_weighted_choice_freedom", category := "cycle_2", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 0 [2] 1, mkE 2 1 [] 5, mkE 3 1 [2] 1, mkE 4 2 [] 2, mkE 5 2 [1] 1] }
  , { name := "cycle2_08_cascade_two_chained_2cycles", category := "cycle_2", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [1] 1, mkE 3 0 [3] 1, mkE 4 3 [4] 1, mkE 5 4 [3] 1, mkE 6 0 [] 1] }

  -- Category 4: 3-cycles & k-cycles (8 cases)
  , { name := "cycle3_01_pure_3cycle", category := "cycle_k", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [0] 1] }
  , { name := "cycle3_02_single_escape_at_root", category := "cycle_k", root := 0
      edges := [mkE 0 0 [] 1, mkE 1 0 [1] 1, mkE 2 1 [2] 1, mkE 3 2 [0] 1] }
  , { name := "cycle3_03_single_escape_at_leaf2", category := "cycle_k", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [0] 1, mkE 3 2 [] 1] }
  , { name := "cycle3_04_two_escapes_dominator_pruned", category := "cycle_k", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 1 [] 2, mkE 3 2 [3] 1, mkE 4 3 [1] 1, mkE 5 3 [] 1] }
  , { name := "cycle3_05_full_tcf_triangle", category := "cycle_k", root := 0
      edges := [mkE 0 0 [1, 2, 3] 1, mkE 1 1 [2] 1, mkE 2 1 [] 1, mkE 3 2 [3] 1, mkE 4 2 [] 1, mkE 5 3 [1] 1, mkE 6 3 [] 1] }
  , { name := "cycle4_06_pure_4cycle", category := "cycle_k", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [3] 1, mkE 3 3 [0] 1] }
  , { name := "cycle4_07_4cycle_escape_at_3", category := "cycle_k", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [3] 1, mkE 3 3 [0] 1, mkE 4 3 [] 1] }
  , { name := "cycle_08_figure8_nested", category := "cycle_k", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [1] 1, mkE 3 1 [3] 1, mkE 4 3 [1] 1, mkE 5 3 [] 1] }

  -- Category 5: Mutual cycles with productive escape & local-dead cascades (8 cases)
  , { name := "localdead_01_one_way_escape_prunes_back", category := "local_dead", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [] 1, mkE 2 1 [2] 1, mkE 3 2 [1] 1] }
  , { name := "localdead_02_two_round_cascade", category := "local_dead", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [3] 1, mkE 3 3 [1] 1, mkE 4 1 [] 1] }
  , { name := "localdead_03_three_round_cascade", category := "local_dead", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2, 3] 1, mkE 2 2 [4] 1, mkE 3 3 [] 1, mkE 4 4 [1] 1, mkE 5 0 [] 5] }
  , { name := "localdead_04_and_edge_one_dead_child", category := "local_dead", root := 0
      edges := [mkE 0 0 [1, 2] 1, mkE 1 1 [] 1, mkE 2 2 [3] 1, mkE 3 3 [2] 1, mkE 4 0 [1] 2] }
  , { name := "localdead_05_and_edge_both_escape", category := "local_dead", root := 0
      edges := [mkE 0 0 [1, 2] 1, mkE 1 1 [2] 1, mkE 2 1 [] 2, mkE 3 2 [1] 1, mkE 4 2 [] 2] }
  , { name := "localdead_06_shared_leaf_with_loop", category := "local_dead", root := 0
      edges := [mkE 0 0 [1, 2] 1, mkE 1 1 [3] 1, mkE 2 2 [3] 1, mkE 3 3 [] 1, mkE 4 3 [1] 1] }
  , { name := "localdead_07_diamond_plus_dead_cycle", category := "local_dead", root := 0
      edges := [mkE 0 0 [1, 2] 1, mkE 1 1 [3] 1, mkE 2 2 [3] 1, mkE 3 3 [] 1, mkE 4 1 [4] 1, mkE 5 4 [1] 1] }
  , { name := "localdead_08_partial_escape_chain", category := "local_dead", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [3] 1, mkE 3 3 [2] 1, mkE 4 2 [] 1, mkE 5 3 [] 1] }

  -- Category 6: Root-context-dead cycles & ancestor dominators (8 cases)
  , { name := "rootctx_01_direct_root_backedge", category := "root_context", root := 0
      edges := [mkE 0 0 [] 2, mkE 1 0 [1] 1, mkE 2 1 [] 1, mkE 3 1 [0] 1] }
  , { name := "rootctx_02_two_hop_root_backedge", category := "root_context", root := 0
      edges := [mkE 0 0 [] 3, mkE 1 0 [1] 1, mkE 2 1 [2] 1, mkE 3 2 [] 1, mkE 4 2 [0] 1] }
  , { name := "rootctx_03_single_dominator_cycle", category := "root_context", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [] 2, mkE 2 1 [2] 1, mkE 3 2 [] 1, mkE 4 2 [1] 1] }
  , { name := "rootctx_04_multichild_cutset_cycle", category := "root_context", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 0 [2] 1, mkE 2 1 [3] 1, mkE 3 1 [] 2, mkE 4 2 [3] 1, mkE 5 2 [] 2, mkE 6 3 [1, 2] 1, mkE 7 3 [] 1] }
  , { name := "rootctx_05_cascade_after_localdead", category := "root_context", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 0 [2] 1, mkE 2 2 [3] 1, mkE 3 3 [2] 1, mkE 4 1 [4] 1, mkE 5 1 [] 2, mkE 6 4 [1] 1, mkE 7 4 [] 1] }
  , { name := "rootctx_06_deep_dominator_chain", category := "root_context", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [2] 1, mkE 2 2 [3] 1, mkE 3 3 [] 1, mkE 4 3 [1] 1, mkE 5 1 [] 4] }
  , { name := "rootctx_07_bypass_rescues_cycle", category := "root_context", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 0 [2] 1, mkE 2 1 [] 2, mkE 3 1 [2] 1, mkE 4 2 [] 2, mkE 5 2 [1] 1] }
  , { name := "rootctx_08_multi_weight_root_context", category := "root_context", root := 0
      edges := [mkE 0 0 [1] 10, mkE 1 1 [2] 1, mkE 2 1 [] 5, mkE 3 2 [1] 1, mkE 4 2 [] 2, mkE 5 0 [] 20] }

  -- Category 7: Disconnected dead islands & unreachable components (8 cases)
  , { name := "island_01_unreachable_leaf", category := "disconnected_island", root := 0
      edges := [mkE 0 0 [] 1, mkE 1 9 [] 1] }
  , { name := "island_02_unreachable_dag", category := "disconnected_island", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [] 1, mkE 2 5 [6, 7] 1, mkE 3 6 [] 1, mkE 4 7 [] 1] }
  , { name := "island_03_unreachable_cycle", category := "disconnected_island", root := 0
      edges := [mkE 0 0 [] 1, mkE 1 4 [5] 1, mkE 2 5 [4] 1] }
  , { name := "island_04_mixed_live_and_islands", category := "disconnected_island", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 1 [] 1, mkE 2 2 [3] 1, mkE 3 3 [] 1, mkE 4 8 [8] 1, mkE 5 9 [10] 1, mkE 6 10 [9] 1] }
  , { name := "island_05_root_no_edges_others_alive", category := "disconnected_island", root := 42
      edges := [mkE 0 1 [] 1, mkE 1 2 [1] 1] }
  , { name := "island_06_dead_parent_orphans_sibling", category := "disconnected_island", root := 0
      edges := [mkE 0 0 [] 1, mkE 1 0 [1, 2] 1, mkE 2 1 [] 1, mkE 3 2 [3] 1, mkE 4 3 [2] 1] }
  , { name := "island_07_multi_disconnected_components", category := "disconnected_island", root := 10
      edges := [mkE 0 10 [11] 1, mkE 1 11 [] 1, mkE 2 20 [] 1, mkE 3 30 [31] 1, mkE 4 31 [] 1, mkE 5 40 [40] 1] }
  , { name := "island_08_dangling_missing_child", category := "disconnected_island", root := 0
      edges := [mkE 0 0 [1] 1, mkE 1 0 [99] 1, mkE 2 1 [] 1, mkE 3 1 [88] 1] }

  -- Category 8: Cost invariance & algebraic/arithmetic cyclic e-graphs (8 cases)
  , { name := "arith_01_add_zero_identity_cycle", category := "arith_cost", root := 0
      -- x ~ add(x, 0): class 0 = {x, add(0, 1)}, class 1 = {0}
      edges := [mkE 0 0 [] 1, mkE 1 0 [0, 1] 2, mkE 2 1 [] 1] }
  , { name := "arith_02_mul_one_and_add_zero", category := "arith_cost", root := 0
      -- class 0 = {x, mul(0, 1), add(0, 2)}, class 1 = {1}, class 2 = {0}
      edges := [mkE 0 0 [] 1, mkE 1 0 [0, 1] 3, mkE 2 0 [0, 2] 2, mkE 3 1 [] 1, mkE 4 2 [] 1] }
  , { name := "arith_03_commutativity_dag", category := "arith_cost", root := 0
      -- add(a, b) ~ add(b, a): acyclic multi-choice, both survive!
      edges := [mkE 0 0 [1, 2] 2, mkE 1 0 [2, 1] 2, mkE 2 1 [] 1, mkE 3 2 [] 1] }
  , { name := "arith_04_associativity_with_self_rewrite", category := "arith_cost", root := 0
      -- (a+b)+c ~ a+(b+c) plus redundant neg(neg(root)) cycle
      edges := [mkE 0 0 [1, 4] 2, mkE 1 0 [2, 5] 2, mkE 2 0 [6] 1, mkE 3 6 [0] 1,
                mkE 4 1 [2, 3] 2, mkE 5 5 [3, 4] 2, mkE 6 2 [] 1, mkE 7 3 [] 1, mkE 8 4 [] 1] }
  , { name := "arith_05_distributivity_shared_subexpr", category := "arith_cost", root := 0
      -- a*(b+c) vs a*b + a*c with a*b+0 self-loop & dead branch
      edges := [mkE 0 0 [1, 4] 3, mkE 1 0 [5, 6] 2, mkE 2 4 [2, 3] 2, mkE 3 5 [1, 2] 3,
                mkE 4 6 [1, 3] 3, mkE 5 1 [] 1, mkE 6 2 [] 1, mkE 7 3 [] 1,
                mkE 8 5 [5, 7] 2, mkE 9 7 [] 1] }
  , { name := "arith_06_double_negation_2cycle", category := "arith_cost", root := 0
      -- c0 = {x, neg(c1)}, c1 = {neg(c0)}: local-dead neg(c1) pruned cleanly!
      edges := [mkE 0 0 [] 1, mkE 1 0 [1] 2, mkE 2 1 [0] 2] }
  , { name := "arith_07_shift_mul_weighted_cost", category := "arith_cost", root := 0
      -- mul(x, 2) (w=5) ~ shl(x, 1) (w=1) ~ add(x, x) (w=2), plus cycle div(mul(x,2), 1)
      edges := [mkE 0 0 [1, 2] 5, mkE 1 0 [1, 3] 1, mkE 2 0 [1, 1] 2, mkE 3 0 [0, 3] 4,
                mkE 4 1 [] 1, mkE 5 2 [] 1, mkE 6 3 [] 1] }
  , { name := "arith_08_adversarial_all_four_prunes", category := "arith_cost", root := 0
      -- Combines self-loop, non-productive 2-cycle, unreachable island, and root-context cycle!
      edges := [mkE 0 0 [1] 2, mkE 1 1 [] 1, mkE 2 0 [0] 1, mkE 3 1 [0] 1,
                mkE 4 1 [2] 1, mkE 5 2 [1] 1, mkE 6 2 [] 3,
                mkE 7 3 [4] 1, mkE 8 4 [3] 1, mkE 9 0 [3] 1,
                mkE 10 9 [] 1] }
  ]

def jsonCase (c : EclearGoldenCase) : String :=
  let (out, st) := eclearPruneWithStats c.root c.edges
  let survIds := out.map (·.id)
  let prodBefore := memNat c.root (productiveFixedPoint c.edges)
  let prodAfter := memNat c.root (productiveFixedPoint out)
  let idem := (eclearPrune c.root out == out)
  strConcat
    [ "    {\n"
    , "      \"name\": ", jsonStr c.name, ",\n"
    , "      \"category\": ", jsonStr c.category, ",\n"
    , "      \"root\": ", natToStr c.root, ",\n"
    , "      \"edges\": [", strJoin ", " (c.edges.map jsonEdge), "],\n"
    , "      \"surviving_ids\": ", jsonNatList survIds, ",\n"
    , "      \"input_nodes\": ", natToStr st.inputNodes, ",\n"
    , "      \"surviving_nodes\": ", natToStr st.survivingNodes, ",\n"
    , "      \"pruned_self_loops\": ", natToStr st.prunedSelfLoops, ",\n"
    , "      \"pruned_non_productive\": ", natToStr st.prunedNonProductive, ",\n"
    , "      \"pruned_unreachable\": ", natToStr st.prunedUnreachable, ",\n"
    , "      \"pruned_root_context_cycles\": ", natToStr st.prunedRootContextCycles, ",\n"
    , "      \"root_productive_before\": ", jsonBool prodBefore, ",\n"
    , "      \"root_productive_after\": ", jsonBool prodAfter, ",\n"
    , "      \"idempotent\": ", jsonBool idem, "\n"
    , "    }"
    ]

def buildEclearPayload : String :=
  strConcat
    [ "{\n"
    , "  \"schema\": \"dred-egglog-eclear-golden-vectors-v1\",\n"
    , "  \"source_paper\": \"arXiv:2612.04180\",\n"
    , "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n"
    , "  \"total_vectors\": ", natToStr canonicalCases.length, ",\n"
    , "  \"eclear_cases\": [\n"
    , strJoin ",\n" (canonicalCases.map jsonCase), "\n"
    , "  ]\n"
    , "}\n"
    ]

end VerifyAxioms.EclearGoldenVectors
