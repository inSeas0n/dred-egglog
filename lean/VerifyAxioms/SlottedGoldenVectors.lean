/-
  VerifyAxioms.SlottedGoldenVectors — Literally Zero-Axiom Pure Executable
  Decremental Slotted α-Symmetry E-Graph Golden Vector Oracle (`dred-egglog v1.4.0`,
  Lean 4.37.0 Pure-Init, `permitted_axioms = []`, 0 `partial`, 0 `sorry`,
  0 `propext`, 0 `Classical.choice`, 0 `Quot.sound`).

  Emits deterministic LF JSON (`../artifacts/slotted_golden_vectors.json`) containing
  64 balanced accept+reject golden vectors (32 accept + 32 reject) across 4 categories:
    1. `subgroup_retraction`  (8 accept + 8 reject)
    2. `canon_orbit`          (8 accept + 8 reject)
    3. `alpha_rename`         (8 accept + 8 reject)
    4. `speculative_rollback` (8 accept + 8 reject)
-/
import Spec.SlottedDRedSpec

open Spec.SlottedDRedSpec

namespace VerifyAxioms.SlottedGoldenVectors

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

private def jsonPair (p : Nat × Nat) : String :=
  strConcat ["[", natToStr p.1, ", ", natToStr p.2, "]"]

private def jsonPerm (π : SlotPerm) : String :=
  strConcat ["[", strJoin ", " (π.map jsonPair), "]"]

private def jsonPermList (ps : List SlotPerm) : String :=
  strConcat ["[", strJoin ", " (ps.map jsonPerm), "]"]

private def jsonEdge (e : SymEdge) : String :=
  strConcat
    [ "{\"edge_id\": ", natToStr e.edgeId
    , ", \"epoch\": ", natToStr e.epoch
    , ", \"class_id\": ", natToStr e.classId
    , ", \"perm\": ", jsonPerm e.perm
    , "}"
    ]

private def jsonOp (op : SlotOp) : String :=
  strConcat
    [ "{\"edge_id\": ", natToStr op.edgeId
    , ", \"class_id\": ", natToStr op.classId
    , ", \"perm\": ", jsonPerm op.perm
    , "}"
    ]

private def jsonTerm : SlottedTerm → String
  | .slot s => strConcat ["{\"kind\": \"slot\", \"s\": ", natToStr s, "}"]
  | .const k => strConcat ["{\"kind\": \"const\", \"tag\": ", natToStr k, "}"]
  | .unary op a =>
      strConcat ["{\"kind\": \"unary\", \"op\": ", natToStr op, ", \"arg\": ", jsonTerm a, "}"]
  | .app op l r =>
      strConcat
        [ "{\"kind\": \"app\", \"op\": ", natToStr op
        , ", \"lhs\": ", jsonTerm l
        , ", \"rhs\": ", jsonTerm r
        , "}"
        ]
  | .bind b body =>
      strConcat ["{\"kind\": \"bind\", \"binder\": ", natToStr b, ", \"body\": ", jsonTerm body, "}"]

private def memPerm (π : SlotPerm) : List SlotPerm → Bool
  | [] => false
  | q :: rest =>
      match cmpPerm π q with
      | .eq => true
      | .lt => memPerm π rest
      | .gt => memPerm π rest

private def bytesEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: r1, b :: r2 => if a.toNat == b.toNat then bytesEq r1 r2 else false

private def strEq (a b : String) : Bool :=
  bytesEq (strBytes a) (strBytes b)

private def listNatEq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: r1, b :: r2 => if a == b then listNatEq r1 r2 else false

private def permListEq : List SlotPerm → List SlotPerm → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | p1 :: r1, p2 :: r2 =>
      match cmpPerm p1 p2 with
      | .eq => permListEq r1 r2
      | .lt => false
      | .gt => false

private def classSymsEq : List (Nat × List SlotPerm) → List (Nat × List SlotPerm) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | (c1, s1) :: r1, (c2, s2) :: r2 =>
      if c1 == c2 && permListEq s1 s2 then classSymsEq r1 r2 else false

private def edgeEq (e1 e2 : SymEdge) : Bool :=
  e1.edgeId == e2.edgeId && e1.epoch == e2.epoch && e1.classId == e2.classId &&
  match cmpPerm e1.perm e2.perm with
  | .eq => true
  | .lt => false
  | .gt => false

private def edgesEq : List SymEdge → List SymEdge → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | e1 :: r1, e2 :: r2 => if edgeEq e1 e2 then edgesEq r1 r2 else false

private def graphEq (g1 g2 : SlottedEGraph) : Bool :=
  g1.baseEpoch == g2.baseEpoch && g1.curEpoch == g2.curEpoch &&
  edgesEq g1.edges g2.edges && classSymsEq g1.classSyms g2.classSyms

private def termEq (a b : SlottedTerm) : Bool :=
  match cmpTerm a b with
  | .eq => true
  | .lt => false
  | .gt => false

-- =============================================================================
-- 1. Common Finite Slot Permutation Builders
-- =============================================================================

private def pId : SlotPerm := []
private def p01 : SlotPerm := [(0, 1), (1, 0)]
private def p12 : SlotPerm := [(1, 2), (2, 1)]
private def p02 : SlotPerm := [(0, 2), (2, 0)]
private def p23 : SlotPerm := [(2, 3), (3, 2)]
private def p03 : SlotPerm := [(0, 3), (3, 0)]
private def p012 : SlotPerm := [(0, 1), (1, 2), (2, 0)]
private def p021 : SlotPerm := [(0, 2), (2, 1), (1, 0)]
private def p0123 : SlotPerm := [(0, 1), (1, 2), (2, 3), (3, 0)]
private def p02_13 : SlotPerm := [(0, 2), (1, 3), (2, 0), (3, 1)]
private def p01_23 : SlotPerm := [(0, 1), (1, 0), (2, 3), (3, 2)]

private def mkE (eid cid : Nat) (p : SlotPerm) : SymEdge :=
  { edgeId := eid, epoch := 0, classId := cid, perm := p }

private def mkOp (eid cid : Nat) (p : SlotPerm) : SlotOp :=
  { edgeId := eid, classId := cid, perm := p }

-- =============================================================================
-- 2. Balanced 64-Case Slotted DRed Golden Corpus (32 Accept + 32 Reject)
-- =============================================================================

def canonicalVectors : List SlottedGoldenVector :=
  -- =========================================================================
  -- Category 1: subgroup_retraction (8 accept + 8 reject = 16)
  -- =========================================================================
  [ { name := "retract_acc_01_redundant_swap", category := "subgroup_retraction", expectAccept := true
      classId := 1, deleteEdgeId := 11
      baseEdges := [mkE 10 1 p01, mkE 11 1 p01]
      specOps := [], queryTerm := .app 1 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 2 }
  , { name := "retract_acc_02_s3_to_z2_surviving_gen", category := "subgroup_retraction", expectAccept := true
      classId := 1, deleteEdgeId := 11
      baseEdges := [mkE 10 1 p01, mkE 11 1 p12]
      specOps := [], queryTerm := .app 1 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 3 }
  , { name := "retract_acc_03_unaffected_class_z2", category := "subgroup_retraction", expectAccept := true
      classId := 2, deleteEdgeId := 10
      baseEdges := [mkE 10 1 p01, mkE 20 2 p12]
      specOps := [], queryTerm := .app 2 (.slot 2) (.slot 1), queryPerm := p12, renameOld := 1, renameNew := 4 }
  , { name := "retract_acc_04_unaffected_class_s3", category := "subgroup_retraction", expectAccept := true
      classId := 2, deleteEdgeId := 10
      baseEdges := [mkE 10 1 p012, mkE 20 2 p01, mkE 21 2 p12]
      specOps := [], queryTerm := .app 3 (.slot 2) (.slot 0), queryPerm := p012, renameOld := 0, renameNew := 5 }
  , { name := "retract_acc_05_z4_drop_square_keep_gen", category := "subgroup_retraction", expectAccept := true
      classId := 1, deleteEdgeId := 11
      baseEdges := [mkE 10 1 p0123, mkE 11 1 p02_13]
      specOps := [], queryTerm := .app 4 (.slot 3) (.slot 0), queryPerm := p02_13, renameOld := 0, renameNew := 5 }
  , { name := "retract_acc_06_id_always_survives_full_wipe", category := "subgroup_retraction", expectAccept := true
      classId := 1, deleteEdgeId := 10
      baseEdges := [mkE 10 1 p01]
      specOps := [], queryTerm := .slot 0, queryPerm := pId, renameOld := 0, renameNew := 1 }
  , { name := "retract_acc_07_delete_missing_edge_noop", category := "subgroup_retraction", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p012]
      specOps := [], queryTerm := .app 5 (.slot 2) (.slot 1), queryPerm := p021, renameOld := 1, renameNew := 4 }
  , { name := "retract_acc_08_klein4_drop_prod_keep_gens", category := "subgroup_retraction", expectAccept := true
      classId := 1, deleteEdgeId := 12
      baseEdges := [mkE 10 1 p01, mkE 11 1 p23, mkE 12 1 p01_23]
      specOps := [], queryTerm := .app 6 (.slot 1) (.slot 3), queryPerm := p01_23, renameOld := 1, renameNew := 5 }

  , { name := "retract_rej_01_z2_sole_edge_deleted", category := "subgroup_retraction", expectAccept := false
      classId := 1, deleteEdgeId := 10
      baseEdges := [mkE 10 1 p01]
      specOps := [], queryTerm := .app 1 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 2 }
  , { name := "retract_rej_02_s3_drop_p12_loses_3cycle", category := "subgroup_retraction", expectAccept := false
      classId := 1, deleteEdgeId := 11
      baseEdges := [mkE 10 1 p01, mkE 11 1 p12]
      specOps := [], queryTerm := .app 1 (.slot 2) (.slot 0), queryPerm := p012, renameOld := 0, renameNew := 3 }
  , { name := "retract_rej_03_s3_drop_p12_loses_p02", category := "subgroup_retraction", expectAccept := false
      classId := 1, deleteEdgeId := 11
      baseEdges := [mkE 10 1 p01, mkE 11 1 p12]
      specOps := [], queryTerm := .app 1 (.slot 2) (.slot 0), queryPerm := p02, renameOld := 0, renameNew := 3 }
  , { name := "retract_rej_04_z3_drop_gen_loses_inv", category := "subgroup_retraction", expectAccept := false
      classId := 1, deleteEdgeId := 10
      baseEdges := [mkE 10 1 p012]
      specOps := [], queryTerm := .app 2 (.slot 2) (.slot 1), queryPerm := p021, renameOld := 1, renameNew := 4 }
  , { name := "retract_rej_05_z4_drop_gen_keep_square_loses_4cycle", category := "subgroup_retraction", expectAccept := false
      classId := 1, deleteEdgeId := 10
      baseEdges := [mkE 10 1 p0123, mkE 11 1 p02_13]
      specOps := [], queryTerm := .app 4 (.slot 3) (.slot 0), queryPerm := p0123, renameOld := 0, renameNew := 5 }
  , { name := "retract_rej_06_klein4_drop_p23_loses_p01_23", category := "subgroup_retraction", expectAccept := false
      classId := 1, deleteEdgeId := 11
      baseEdges := [mkE 10 1 p01, mkE 11 1 p23]
      specOps := [], queryTerm := .app 6 (.slot 1) (.slot 3), queryPerm := p01_23, renameOld := 1, renameNew := 5 }
  , { name := "retract_rej_07_s4_drop_p23_loses_p03", category := "subgroup_retraction", expectAccept := false
      classId := 1, deleteEdgeId := 12
      baseEdges := [mkE 10 1 p01, mkE 11 1 p12, mkE 12 1 p23]
      specOps := [], queryTerm := .app 7 (.slot 3) (.slot 0), queryPerm := p03, renameOld := 0, renameNew := 4 }
  , { name := "retract_rej_08_multiclass_shared_eid_retract", category := "subgroup_retraction", expectAccept := false
      classId := 2, deleteEdgeId := 10
      baseEdges := [mkE 10 1 p01, mkE 10 2 p12, mkE 20 2 p01]
      specOps := [], queryTerm := .app 8 (.slot 2) (.slot 0), queryPerm := p012, renameOld := 0, renameNew := 4 }

  -- =========================================================================
  -- Category 2: canon_orbit (8 accept + 8 reject = 16)
  -- =========================================================================
  , { name := "orbit_acc_01_swap01_binary", category := "canon_orbit", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [], queryTerm := .app 5 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 2 }
  , { name := "orbit_acc_02_s3_nested_app", category := "canon_orbit", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01, mkE 11 1 p12]
      specOps := [], queryTerm := .app 1 (.slot 2) (.app 2 (.slot 1) (.slot 0)), queryPerm := p012, renameOld := 0, renameNew := 4 }
  , { name := "orbit_acc_03_s3_inv_cycle", category := "canon_orbit", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01, mkE 11 1 p12]
      specOps := [], queryTerm := .app 1 (.slot 2) (.slot 1), queryPerm := p021, renameOld := 1, renameNew := 4 }
  , { name := "orbit_acc_04_z3_binder_equivariant", category := "canon_orbit", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p012]
      specOps := [], queryTerm := .bind 2 (.app 3 (.slot 1) (.slot 0)), queryPerm := p012, renameOld := 0, renameNew := 5 }
  , { name := "orbit_acc_05_klein4_four_slots", category := "canon_orbit", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01, mkE 11 1 p23]
      specOps := [], queryTerm := .app 4 (.app 5 (.slot 1) (.slot 0)) (.app 5 (.slot 3) (.slot 2)), queryPerm := p01_23, renameOld := 0, renameNew := 6 }
  , { name := "orbit_acc_06_z4_rotation", category := "canon_orbit", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p0123]
      specOps := [], queryTerm := .app 2 (.slot 3) (.slot 1), queryPerm := p02_13, renameOld := 1, renameNew := 5 }
  , { name := "orbit_acc_07_unary_swap", category := "canon_orbit", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [], queryTerm := .unary 9 (.slot 1), queryPerm := p01, renameOld := 1, renameNew := 3 }
  , { name := "orbit_acc_08_const_invariant", category := "canon_orbit", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [], queryTerm := .const 42, queryPerm := p01, renameOld := 0, renameNew := 1 }

  , { name := "orbit_rej_01_unsymmetric_class_swap", category := "canon_orbit", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := []
      specOps := [], queryTerm := .app 5 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 2 }
  , { name := "orbit_rej_02_after_swap_retracted", category := "canon_orbit", expectAccept := false
      classId := 1, deleteEdgeId := 10
      baseEdges := [mkE 10 1 p01]
      specOps := [], queryTerm := .app 5 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 2 }
  , { name := "orbit_rej_03_z2_does_not_contain_p12", category := "canon_orbit", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [], queryTerm := .app 5 (.slot 2) (.slot 0), queryPerm := p12, renameOld := 0, renameNew := 4 }
  , { name := "orbit_rej_04_z3_does_not_contain_odd_swap", category := "canon_orbit", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p012]
      specOps := [], queryTerm := .app 5 (.slot 0) (.app 6 (.slot 1) (.slot 2)), queryPerm := p01, renameOld := 0, renameNew := 5 }
  , { name := "orbit_rej_05_s3_retracted_to_z2_breaks_cycle", category := "canon_orbit", expectAccept := false
      classId := 1, deleteEdgeId := 11
      baseEdges := [mkE 10 1 p01, mkE 11 1 p12]
      specOps := [], queryTerm := .app 1 (.slot 2) (.slot 0), queryPerm := p012, renameOld := 0, renameNew := 5 }
  , { name := "orbit_rej_06_klein4_does_not_contain_p12", category := "canon_orbit", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01, mkE 11 1 p23]
      specOps := [], queryTerm := .app 1 (.slot 0) (.slot 2), queryPerm := p12, renameOld := 0, renameNew := 5 }
  , { name := "orbit_rej_07_binder_outside_subgroup", category := "canon_orbit", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [], queryTerm := .bind 2 (.slot 0), queryPerm := p12, renameOld := 0, renameNew := 4 }
  , { name := "orbit_rej_08_z4_does_not_contain_p01", category := "canon_orbit", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p0123]
      specOps := [], queryTerm := .app 3 (.slot 0) (.app 4 (.slot 1) (.slot 2)), queryPerm := p01, renameOld := 0, renameNew := 5 }

  -- =========================================================================
  -- Category 3: alpha_rename (8 accept [clean, no capture hazard] + 8 reject [naive M03 captures])
  -- =========================================================================
  , { name := "rename_acc_01_plain_slot", category := "alpha_rename", expectAccept := true
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .slot 0, queryPerm := pId, renameOld := 0, renameNew := 3 }
  , { name := "rename_acc_02_const_no_slots", category := "alpha_rename", expectAccept := true
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .const 7, queryPerm := pId, renameOld := 0, renameNew := 1 }
  , { name := "rename_acc_03_self_rename_noop", category := "alpha_rename", expectAccept := true
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .bind 1 (.app 2 (.slot 0) (.slot 1)), queryPerm := pId, renameOld := 0, renameNew := 0 }
  , { name := "rename_acc_04_shadowed_binder_noop", category := "alpha_rename", expectAccept := true
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .bind 0 (.app 2 (.slot 0) (.slot 2)), queryPerm := pId, renameOld := 0, renameNew := 2 }
  , { name := "rename_acc_05_disjoint_binder_clean", category := "alpha_rename", expectAccept := true
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .bind 5 (.app 2 (.slot 0) (.slot 5)), queryPerm := pId, renameOld := 0, renameNew := 2 }
  , { name := "rename_acc_06_merge_two_free_slots", category := "alpha_rename", expectAccept := true
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .app 4 (.slot 0) (.slot 2), queryPerm := pId, renameOld := 0, renameNew := 2 }
  , { name := "rename_acc_07_unary_clean", category := "alpha_rename", expectAccept := true
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .unary 3 (.bind 4 (.app 1 (.slot 0) (.slot 4))), queryPerm := pId, renameOld := 0, renameNew := 1 }
  , { name := "rename_acc_08_absent_old_slot", category := "alpha_rename", expectAccept := true
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .bind 1 (.app 2 (.slot 1) (.slot 2)), queryPerm := pId, renameOld := 0, renameNew := 1 }

  , { name := "rename_rej_01_direct_binder_capture", category := "alpha_rename", expectAccept := false
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .bind 1 (.app 7 (.slot 0) (.slot 1)), queryPerm := pId, renameOld := 0, renameNew := 1 }
  , { name := "rename_rej_02_unary_body_capture", category := "alpha_rename", expectAccept := false
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .bind 2 (.unary 3 (.slot 0)), queryPerm := pId, renameOld := 0, renameNew := 2 }
  , { name := "rename_rej_03_nested_double_binder_capture", category := "alpha_rename", expectAccept := false
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .bind 3 (.bind 1 (.app 5 (.slot 0) (.slot 3))), queryPerm := pId, renameOld := 0, renameNew := 1 }
  , { name := "rename_rej_04_outer_binder_capture_inner_free", category := "alpha_rename", expectAccept := false
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .bind 1 (.bind 2 (.app 5 (.slot 0) (.slot 2))), queryPerm := pId, renameOld := 0, renameNew := 1 }
  , { name := "rename_rej_05_repeated_binder_same_name", category := "alpha_rename", expectAccept := false
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .bind 1 (.bind 1 (.slot 0)), queryPerm := pId, renameOld := 0, renameNew := 1 }
  , { name := "rename_rej_06_app_left_capture_right_const", category := "alpha_rename", expectAccept := false
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .app 8 (.bind 4 (.slot 2)) (.const 9), queryPerm := pId, renameOld := 2, renameNew := 4 }
  , { name := "rename_rej_07_sibling_binders_both_hazard", category := "alpha_rename", expectAccept := false
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .app 6 (.bind 2 (.slot 0)) (.bind 2 (.app 1 (.slot 0) (.slot 2))), queryPerm := pId, renameOld := 0, renameNew := 2 }
  , { name := "rename_rej_08_deep_capture_under_shadow_free_mix", category := "alpha_rename", expectAccept := false
      classId := 1, deleteEdgeId := 999, baseEdges := [], specOps := []
      queryTerm := .bind 5 (.app 2 (.bind 0 (.slot 0)) (.bind 1 (.slot 0))), queryPerm := pId, renameOld := 0, renameNew := 1 }

  -- =========================================================================
  -- Category 4: speculative_rollback (8 accept [base survives] + 8 reject [speculative ghost vanishes])
  -- =========================================================================
  , { name := "rollback_acc_01_base_z2_survives_spec_s3", category := "speculative_rollback", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [mkOp 30 1 p12]
      queryTerm := .app 1 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 3 }
  , { name := "rollback_acc_02_base_untouched_class_survives", category := "speculative_rollback", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p012]
      specOps := [mkOp 30 2 p01, mkOp 31 3 p12]
      queryTerm := .app 2 (.slot 2) (.slot 0), queryPerm := p021, renameOld := 0, renameNew := 4 }
  , { name := "rollback_acc_03_empty_spec_noop", category := "speculative_rollback", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01, mkE 11 1 p12]
      specOps := []
      queryTerm := .app 3 (.slot 2) (.slot 1), queryPerm := p012, renameOld := 1, renameNew := 4 }
  , { name := "rollback_acc_04_duplicate_spec_preserves_base", category := "speculative_rollback", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [mkOp 30 1 p01]
      queryTerm := .app 1 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 2 }
  , { name := "rollback_acc_05_base_z4_survives_spec_p01", category := "speculative_rollback", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p0123]
      specOps := [mkOp 30 1 p01]
      queryTerm := .app 4 (.slot 3) (.slot 1), queryPerm := p02_13, renameOld := 1, renameNew := 5 }
  , { name := "rollback_acc_06_base_klein4_survives_spec_cycle", category := "speculative_rollback", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01, mkE 11 1 p23]
      specOps := [mkOp 30 1 p12]
      queryTerm := .app 5 (.slot 1) (.slot 3), queryPerm := p01_23, renameOld := 1, renameNew := 5 }
  , { name := "rollback_acc_07_id_survives_new_spec_class_wipe", category := "speculative_rollback", expectAccept := true
      classId := 9, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [mkOp 30 9 p01]
      queryTerm := .slot 0, queryPerm := pId, renameOld := 0, renameNew := 1 }
  , { name := "rollback_acc_08_nonbijective_spec_ignored_and_rolled_back", category := "speculative_rollback", expectAccept := true
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [mkOp 30 1 [(0, 1), (1, 1)]]
      queryTerm := .app 1 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 2 }

  , { name := "rollback_rej_01_spec_swap_vanishes_on_empty_base", category := "speculative_rollback", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := []
      specOps := [mkOp 30 1 p01]
      queryTerm := .app 1 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 2 }
  , { name := "rollback_rej_02_spec_derived_3cycle_vanishes", category := "speculative_rollback", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [mkOp 30 1 p12]
      queryTerm := .app 1 (.slot 2) (.slot 0), queryPerm := p012, renameOld := 0, renameNew := 3 }
  , { name := "rollback_rej_03_spec_derived_p02_vanishes", category := "speculative_rollback", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [mkOp 30 1 p12]
      queryTerm := .app 1 (.slot 2) (.slot 0), queryPerm := p02, renameOld := 0, renameNew := 3 }
  , { name := "rollback_rej_04_fresh_spec_class_vanishes", category := "speculative_rollback", expectAccept := false
      classId := 3, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01, mkE 20 2 p12]
      specOps := [mkOp 30 3 p01]
      queryTerm := .app 2 (.slot 1) (.slot 0), queryPerm := p01, renameOld := 0, renameNew := 3 }
  , { name := "rollback_rej_05_spec_s4_expansion_vanishes", category := "speculative_rollback", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01, mkE 11 1 p12]
      specOps := [mkOp 30 1 p23]
      queryTerm := .app 3 (.slot 3) (.slot 0), queryPerm := p03, renameOld := 0, renameNew := 4 }
  , { name := "rollback_rej_06_spec_z3_inv_vanishes", category := "speculative_rollback", expectAccept := false
      classId := 2, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [mkOp 30 2 p012]
      queryTerm := .app 4 (.slot 2) (.slot 1), queryPerm := p021, renameOld := 1, renameNew := 4 }
  , { name := "rollback_rej_07_spec_klein4_cross_prod_vanishes", category := "speculative_rollback", expectAccept := false
      classId := 1, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01]
      specOps := [mkOp 30 1 p23]
      queryTerm := .app 5 (.slot 1) (.slot 3), queryPerm := p01_23, renameOld := 1, renameNew := 5 }
  , { name := "rollback_rej_08_multi_spec_batch_all_retracted", category := "speculative_rollback", expectAccept := false
      classId := 2, deleteEdgeId := 999
      baseEdges := [mkE 10 1 p01, mkE 20 2 p01]
      specOps := [mkOp 30 2 p012, mkOp 31 3 p12]
      queryTerm := .app 6 (.slot 2) (.slot 0), queryPerm := p012, renameOld := 0, renameNew := 4 }
  ]

-- =============================================================================
-- 3. Deterministic Pure-Init JSON Evaluation & Payload Builder
-- =============================================================================

private def mkBaseGraph (es : List SymEdge) : SlottedEGraph :=
  { baseEpoch := 0, curEpoch := 0, edges := es, classSyms := rebuildClassSyms es }

def jsonVector (v : SlottedGoldenVector) : String :=
  let g0 := mkBaseGraph v.baseEdges
  let gDel := dredDeleteSlotEdge g0 v.deleteEdgeId
  let gReb := rebuildSlotted (removeEdge g0 v.deleteEdgeId)
  let delMatchesRebuild := classSymsEq (activeSymmetries gDel) (activeSymmetries gReb)
  let symsAfterDel := activeSymmetriesOf gDel v.classId
  let qCanon := canonPerm v.queryPerm
  let permActiveAfterDel := memPerm qCanon symsAfterDel
  let orbitT := canonOrbit gDel v.classId v.queryTerm
  let orbitPT := canonOrbit gDel v.classId (applyPermToTerm v.queryPerm v.queryTerm)
  let orbitInvariant := termEq orbitPT orbitT
  let suppBefore := effSupport v.queryTerm
  let expectedSuppAfter := replaceSlot suppBefore v.renameOld v.renameNew
  let renamedSafe := renameSlot v.queryTerm v.renameOld v.renameNew
  let suppAfterSafe := effSupport renamedSafe
  let safeNoCapture := listNatEq suppAfterSafe expectedSuppAfter
  let renamedNaive := renameSlotMutantM03 v.queryTerm v.renameOld v.renameNew
  let naiveWouldCapture := !(listNatEq (effSupport renamedNaive) expectedSuppAfter)
  let gSpec := applySpeculative g0 v.specOps
  let gRoll := rollbackSlotted gSpec
  let symsInSpec := activeSymmetriesOf gSpec v.classId
  let symsAfterRoll := activeSymmetriesOf gRoll v.classId
  let rollbackExact := graphEq gRoll g0
  let permActiveInSpec := memPerm qCanon symsInSpec
  let permActiveAfterRoll := memPerm qCanon symsAfterRoll
  let evalAccept :=
    if strEq v.category "subgroup_retraction" then permActiveAfterDel
    else if strEq v.category "canon_orbit" then orbitInvariant
    else if strEq v.category "alpha_rename" then (!naiveWouldCapture) && safeNoCapture
    else permActiveAfterRoll
  strConcat
    [ "    {\n"
    , "      \"name\": ", jsonStr v.name, ",\n"
    , "      \"category\": ", jsonStr v.category, ",\n"
    , "      \"expect_accept\": ", jsonBool v.expectAccept, ",\n"
    , "      \"eval_accept\": ", jsonBool evalAccept, ",\n"
    , "      \"class_id\": ", natToStr v.classId, ",\n"
    , "      \"delete_edge_id\": ", natToStr v.deleteEdgeId, ",\n"
    , "      \"base_edges\": [", strJoin ", " (v.baseEdges.map jsonEdge), "],\n"
    , "      \"spec_ops\": [", strJoin ", " (v.specOps.map jsonOp), "],\n"
    , "      \"query_term\": ", jsonTerm v.queryTerm, ",\n"
    , "      \"query_perm\": ", jsonPerm v.queryPerm, ",\n"
    , "      \"rename_old\": ", natToStr v.renameOld, ",\n"
    , "      \"rename_new\": ", natToStr v.renameNew, ",\n"
    , "      \"delete_matches_rebuild\": ", jsonBool delMatchesRebuild, ",\n"
    , "      \"surviving_sym_count\": ", natToStr symsAfterDel.length, ",\n"
    , "      \"surviving_syms\": ", jsonPermList symsAfterDel, ",\n"
    , "      \"perm_active_after_delete\": ", jsonBool permActiveAfterDel, ",\n"
    , "      \"canon_orbit_term\": ", jsonTerm orbitT, ",\n"
    , "      \"canon_orbit_perm_term\": ", jsonTerm orbitPT, ",\n"
    , "      \"canon_orbit_invariant\": ", jsonBool orbitInvariant, ",\n"
    , "      \"eff_support_before\": ", jsonNatList suppBefore, ",\n"
    , "      \"eff_support_after_rename\": ", jsonNatList suppAfterSafe, ",\n"
    , "      \"renamed_term\": ", jsonTerm renamedSafe, ",\n"
    , "      \"safe_no_capture\": ", jsonBool safeNoCapture, ",\n"
    , "      \"naive_would_capture\": ", jsonBool naiveWouldCapture, ",\n"
    , "      \"spec_sym_count\": ", natToStr symsInSpec.length, ",\n"
    , "      \"rollback_sym_count\": ", natToStr symsAfterRoll.length, ",\n"
    , "      \"rollback_exact\": ", jsonBool rollbackExact, ",\n"
    , "      \"perm_active_in_spec\": ", jsonBool permActiveInSpec, ",\n"
    , "      \"perm_active_after_rollback\": ", jsonBool permActiveAfterRoll, "\n"
    , "    }"
    ]

private def countAccept : List SlottedGoldenVector → Nat
  | [] => 0
  | v :: rest => (if v.expectAccept then 1 else 0) + countAccept rest

private def countReject : List SlottedGoldenVector → Nat
  | [] => 0
  | v :: rest => (if v.expectAccept then 0 else 1) + countReject rest

def buildSlottedPayload : String :=
  strConcat
    [ "{\n"
    , "  \"schema\": \"dred-egglog-slotted-golden-vectors-v1\",\n"
    , "  \"source_paper\": \"arXiv:2609.03998\",\n"
    , "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n"
    , "  \"total_vectors\": ", natToStr canonicalVectors.length, ",\n"
    , "  \"accept_vectors\": ", natToStr (countAccept canonicalVectors), ",\n"
    , "  \"reject_vectors\": ", natToStr (countReject canonicalVectors), ",\n"
    , "  \"slotted_cases\": [\n"
    , strJoin ",\n" (canonicalVectors.map jsonVector), "\n"
    , "  ]\n"
    , "}\n"
    ]

end VerifyAxioms.SlottedGoldenVectors
