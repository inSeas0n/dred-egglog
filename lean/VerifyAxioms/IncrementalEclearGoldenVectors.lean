/-
  VerifyAxioms.IncrementalEclearGoldenVectors — Literally Zero-Axiom Pure Executable
  v1.5.0 Dynamic Incremental & Decremental Eclear Golden Vector Oracle (`arXiv:2612.04180`,
  Lean 4.37.0 Pure-Init, `permitted_axioms = []`, 0 `partial`, 0 `sorry`, 0 `propext`,
  0 `Classical.choice`, 0 `Quot.sound`).

  Emits deterministic LF JSON (`../artifacts/incremental_eclear_golden_vectors.json`)
  containing 64 canonical dynamic transition vectors across 8 categories (8 each):
    1. irrelevant_island_add     (Tier-1 O(|Delta|) irrelevance skip)
    2. pruned_only_deact         (Tier-2A O(|D|) pruned-only deactivation skip)
    3. pure_shrink_surviving     (Tier-2B monotone pure-shrink on surviving core)
    4. self_loop_insert_skip     (Tier-3A O(1) self-loop insertion skip)
    5. insert_revival_cascade    (Tier-3B leaf/bridge insertion reviving dead subgraph)
    6. split_unloop_revival      (DRed class split un-looping a pruned self-loop)
    7. root_context_revival      (Alternative root path reviving root-context-dead edge)
    8. multi_step_mixed_cycles   (Compound cyclic arithmetic & multi-SCC transitions)
-/
import Spec.EclearSpec
import Spec.IncrementalEclearSpec

open Spec.EclearSpec
open Spec.IncrementalEclearSpec

namespace VerifyAxioms.IncrementalEclearGoldenVectors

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

private def jsonEdgeList (es : List HyperEdge) : String :=
  strConcat ["[", strJoin ", " (es.map jsonEdge), "]"]

private def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x <= y then x :: y :: ys else y :: insertSortedNat x ys

private def sortNatList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSortedNat x (sortNatList xs)

private def edgeIDs (es : List HyperEdge) : List Nat :=
  sortNatList (es.map (fun e => e.id))

private def natListsEqual : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then natListsEqual xs ys else false

-- =============================================================================
-- 1. 64 Canonical Dynamic Incremental & Decremental Eclear Transition Cases
-- =============================================================================

structure DynamicEclearCase where
  name         : String
  category     : String
  root         : Nat
  beforeEdges  : List HyperEdge
  afterEdges   : List HyperEdge
  deletedEdges : List HyperEdge
  isPureShrink : Bool

private def mkE (id head : Nat) (children : List Nat) (weight : Nat := 1) : HyperEdge :=
  ⟨id, head, children, weight⟩

-- Category 1: irrelevant_island_add (8 cases — Tier-1 O(|Delta|) irrelevance skips)
private def mkIrrelevantCase (k : Nat) : DynamicEclearCase :=
  let base :=
    [ mkE 0 0 [1]
    , mkE 1 1 [2]
    , mkE 2 2 []
    , mkE 3 0 [0]
    , mkE 4 1 [0]
    ]
  let island :=
    [ mkE (10 + k) (20 + k) []
    , mkE (20 + k) (21 + k) [20 + k, 21 + k]
    , mkE (30 + k) (22 + k) [20 + k, 1]
    ]
  { name := strConcat ["irrelevant_island_", natToStr k]
  , category := "irrelevant_island_add"
  , root := 0
  , beforeEdges := base
  , afterEdges := base ++ island
  , deletedEdges := []
  , isPureShrink := false
  }

-- Category 2: pruned_only_deact (8 cases — Tier-2A deleting already-pruned edges)
private def mkPrunedOnlyDeactCase (k : Nat) : DynamicEclearCase :=
  let surv :=
    [ mkE 0 0 [1]
    , mkE 1 1 [2]
    , mkE 2 2 []
    , mkE 3 0 [2]
    ]
  let pruned :=
    [ mkE (10 + k) 0 [0]             -- self-loop
    , mkE (20 + k) 1 [0]             -- root back-edge
    , mkE (30 + k) (50 + k) []       -- unreachable island
    , mkE (40 + k) 3 [4]             -- non-productive 2-cycle
    , mkE (41 + k) 4 [3]
    ]
  let del := [ mkE (10 + k) 0 [0], mkE (20 + k) 1 [0], mkE (30 + k) (50 + k) [] ]
  { name := strConcat ["pruned_only_deact_", natToStr k]
  , category := "pruned_only_deact"
  , root := 0
  , beforeEdges := surv ++ pruned
  , afterEdges := removeEdges (surv ++ pruned) del
  , deletedEdges := del
  , isPureShrink := true
  }

-- Category 3: pure_shrink_surviving (8 cases — Tier-2B deleting surviving edges)
private def mkPureShrinkCase (k : Nat) : DynamicEclearCase :=
  let g :=
    [ mkE 0 0 [1]
    , mkE 1 0 [2]
    , mkE 2 1 [3]
    , mkE 3 2 [3]
    , mkE 4 3 []
    , mkE 5 1 [1]          -- pruned self-loop
    , mkE 6 2 [0]          -- pruned root back-edge
    , mkE (7 + k) 0 [3]    -- extra surviving shortcut
    ]
  let del :=
    if k % 2 == 0 then [ mkE 0 0 [1], mkE 5 1 [1] ]
    else [ mkE 1 0 [2], mkE (7 + k) 0 [3] ]
  { name := strConcat ["pure_shrink_surviving_", natToStr k]
  , category := "pure_shrink_surviving"
  , root := 0
  , beforeEdges := g
  , afterEdges := removeEdges g del
  , deletedEdges := del
  , isPureShrink := true
  }

-- Category 4: self_loop_insert_skip (8 cases — Tier-3A inserting direct self-loops)
private def mkSelfLoopInsertCase (k : Nat) : DynamicEclearCase :=
  let base :=
    [ mkE 0 0 [1, 2]
    , mkE 1 1 []
    , mkE 2 2 [1]
    ]
  let added :=
    [ mkE (10 + k) 0 [0]
    , mkE (20 + k) 1 [1, 2]
    , mkE (30 + k) 2 [0, 2]
    ]
  { name := strConcat ["self_loop_insert_", natToStr k]
  , category := "self_loop_insert_skip"
  , root := 0
  , beforeEdges := base
  , afterEdges := added ++ base
  , deletedEdges := []
  , isPureShrink := false
  }

-- Category 5: insert_revival_cascade (8 cases — Tier-3B inserting leaf/bridge revives dead cone)
private def mkInsertRevivalCase (k : Nat) : DynamicEclearCase :=
  let pre :=
    [ mkE 0 0 [1]
    , mkE 1 1 [2]
    , mkE 2 2 [3]
    , mkE 3 0 [0]          -- self-loop stays pruned
    , mkE (4 + k) 1 [4]
    ]
  let added :=
    if k % 2 == 0 then [ mkE 10 3 [] ]
    else [ mkE 10 3 [], mkE 11 4 [] ]
  { name := strConcat ["insert_revival_", natToStr k]
  , category := "insert_revival_cascade"
  , root := 0
  , beforeEdges := pre
  , afterEdges := pre ++ added
  , deletedEdges := []
  , isPureShrink := false
  }

-- Category 6: split_unloop_revival (8 cases — DRed split un-loops a pruned self-loop)
private def mkSplitUnloopCase (k : Nat) : DynamicEclearCase :=
  let pre :=
    [ mkE 0 0 [1]
    , mkE 1 1 []
    , mkE 2 1 [1]          -- self-loop before split!
    , mkE (3 + k) 0 [2]    -- unreachable/unproductive before split creates class 2
    ]
  let post :=
    [ mkE 0 0 [2]
    , mkE 1 1 []
    , mkE 2 2 [1]          -- un-looped after split!
    , mkE (3 + k) 0 [1]
    ]
  { name := strConcat ["split_unloop_revival_", natToStr k]
  , category := "split_unloop_revival"
  , root := 0
  , beforeEdges := pre
  , afterEdges := post
  , deletedEdges := []
  , isPureShrink := false
  }

-- Category 7: root_context_revival (8 cases — new root path revives root-context-dead edge)
private def mkRootContextRevivalCase (k : Nat) : DynamicEclearCase :=
  let pre :=
    [ mkE 0 0 [1]
    , mkE 1 1 [2]
    , mkE 2 2 [1]          -- root-context-dead in pre (all paths 0->2 go through 1)!
    , mkE 3 1 []
    , mkE 4 2 []
    , mkE (5 + k) 0 [0]
    ]
  let post := pre ++ [ mkE 10 0 [2] ]  -- bypass 0 -> 2 revives edge 2 (2 <- [1])!
  { name := strConcat ["root_context_revival_", natToStr k]
  , category := "root_context_revival"
  , root := 0
  , beforeEdges := pre
  , afterEdges := post
  , deletedEdges := []
  , isPureShrink := false
  }

-- Category 8: multi_step_mixed_cycles (8 cases — multi-SCC & diamond cyclic transitions)
private def mkMixedCycleCase (k : Nat) : DynamicEclearCase :=
  let pre :=
    [ mkE 0 0 [1, 2]
    , mkE 1 1 [3]
    , mkE 2 2 [3]
    , mkE 3 3 []
    , mkE 4 1 [2]
    , mkE 5 2 [1]
    , mkE 6 3 [0]          -- root back-edge
    , mkE 7 1 [1]          -- self-loop
    , mkE (8 + k) 9 [9]    -- unreachable self-loop
    ]
  let post :=
    if k % 2 == 0 then
      -- Pure shrink removing edge 4 (1 <- [2]) and edge 6 (root back-edge)
      removeEdges pre [ mkE 4 1 [2], mkE 6 3 [0] ]
    else
      -- Revival adding shortcut 0 -> [3] and leaf 2 <- [] while dropping self-loop 7
      removeEdges pre [ mkE 7 1 [1] ] ++ [ mkE 20 0 [3], mkE 21 2 [] ]
  let del := if k % 2 == 0 then [ mkE 4 1 [2], mkE 6 3 [0] ] else []
  { name := strConcat ["multi_step_mixed_", natToStr k]
  , category := "multi_step_mixed_cycles"
  , root := 0
  , beforeEdges := pre
  , afterEdges := post
  , deletedEdges := del
  , isPureShrink := (k % 2 == 0)
  }

private def gen8 (f : Nat → DynamicEclearCase) : List DynamicEclearCase :=
  [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7]

def canonicalDynamicCases : List DynamicEclearCase :=
  gen8 mkIrrelevantCase ++
  gen8 mkPrunedOnlyDeactCase ++
  gen8 mkPureShrinkCase ++
  gen8 mkSelfLoopInsertCase ++
  gen8 mkInsertRevivalCase ++
  gen8 mkSplitUnloopCase ++
  gen8 mkRootContextRevivalCase ++
  gen8 mkMixedCycleCase

def jsonDynamicCase (c : DynamicEclearCase) : String :=
  let beforePruned := eclearPrune c.root c.beforeEdges
  let afterPruned := eclearPrune c.root c.afterEdges
  let shrinkPruned :=
    if c.isPureShrink then pureShrinkPrune c.root c.beforeEdges c.deletedEdges
    else afterPruned
  let beforeIDs := edgeIDs beforePruned
  let afterIDs := edgeIDs afterPruned
  let shrinkIDs := edgeIDs shrinkPruned
  let unchanged := natListsEqual beforeIDs afterIDs
  let sandwichExact := natListsEqual shrinkIDs afterIDs
  strConcat
    [ "    {\n"
    , "      \"name\": ", jsonStr c.name, ",\n"
    , "      \"category\": ", jsonStr c.category, ",\n"
    , "      \"root\": ", natToStr c.root, ",\n"
    , "      \"is_pure_shrink\": ", jsonBool c.isPureShrink, ",\n"
    , "      \"before_edges\": ", jsonEdgeList c.beforeEdges, ",\n"
    , "      \"after_edges\": ", jsonEdgeList c.afterEdges, ",\n"
    , "      \"deleted_edges\": ", jsonEdgeList c.deletedEdges, ",\n"
    , "      \"expected_before_ids\": ", jsonNatList beforeIDs, ",\n"
    , "      \"expected_after_ids\": ", jsonNatList afterIDs, ",\n"
    , "      \"expected_pure_shrink_ids\": ", jsonNatList shrinkIDs, ",\n"
    , "      \"expected_before_count\": ", natToStr beforeIDs.length, ",\n"
    , "      \"expected_after_count\": ", natToStr afterIDs.length, ",\n"
    , "      \"invariant_unchanged\": ", jsonBool unchanged, ",\n"
    , "      \"sandwich_exact\": ", jsonBool sandwichExact, "\n"
    , "    }"
    ]

def buildIncrementalEclearPayload : String :=
  strConcat
    [ "{\n"
    , "  \"schema\": \"dred-egglog-incremental-eclear-golden-vectors-v1\",\n"
    , "  \"source_paper\": \"arXiv:2612.04180\",\n"
    , "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n"
    , "  \"axioms\": [],\n"
    , "  \"total_vectors\": ", natToStr canonicalDynamicCases.length, ",\n"
    , "  \"dynamic_eclear_cases\": [\n"
    , strJoin ",\n" (canonicalDynamicCases.map jsonDynamicCase), "\n"
    , "  ]\n"
    , "}\n"
    ]

end VerifyAxioms.IncrementalEclearGoldenVectors
