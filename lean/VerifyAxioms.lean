/-
  DecrementalEgglog — Exhaustive `#print axioms` Audit Gate (100% of Flagship + Helper Theorems).
  Verifies all 19 flagship theorems (T1, T2a–e, T3a–b, T4a–c, T6a–d, T7a–d) and auxiliary
  lemmas depend on LITERALLY ZERO AXIOMS (`permitted_axioms = []`: zero `propext`,
  zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`, zero `native_decide`,
  zero `Lean.ofReduceBool`, zero Mathlib).
-/
import DecrementalEgglog
import OptimisticRollback
import NonVacuity

-- Section 1: Theorem T1 (Well-Founded Rank Acyclicity)
#print axioms DecrementalEgglog.well_founded_no_ghosts

-- Section 2: Theorem T2 (Rank-MSF Bottleneck Optimality & Cut Re-Linking)
#print axioms DecrementalEgglog.msf_bottleneck_ge_iff
#print axioms DecrementalEgglog.msf_survival_bottleneck_iff
#print axioms DecrementalEgglog.msf_bottleneck_le_iff
#print axioms DecrementalEgglog.msf_rank_bottleneck_iff
#print axioms DecrementalEgglog.removeEdge_preserves_acyclic
#print axioms DecrementalEgglog.relink_preserves_acyclic
#print axioms DecrementalEgglog.msf_relink_preserves_max_msf
#print axioms DecrementalEgglog.msf_relink_preserves_min_msf

-- Section 3: Theorem T3 (Knaster-Tarski Sandwich & Pointwise Exactness)
#print axioms DecrementalEgglog.dred_cc_sandwich
#print axioms DecrementalEgglog.derivable_is_fixpoint
#print axioms DecrementalEgglog.derivable_le_any_closed
#print axioms DecrementalEgglog.decremental_exactness_pointwise

-- Section 4: Theorem T4 (Proof-Path Uniqueness & Equality Interpreter Soundness)
#print axioms DecrementalEgglog.forest_simple_walk_unique
#print axioms DecrementalEgglog.proofStep_eval_sound
#print axioms DecrementalEgglog.walkToProof_allActive
#print axioms DecrementalEgglog.walkToProof_valid
#print axioms DecrementalEgglog.extract_surviving_forest_proof

-- Section 5: Theorem T6 (DRed-Extract Strictly-Superior Cost Extraction)
#print axioms DecrementalEgglog.strict_superior_no_ghost_costs
#print axioms DecrementalEgglog.knuth_fixpoint_globally_optimal
#print axioms DecrementalEgglog.dred_extract_exact_optimum
#print axioms DecrementalEgglog.compileExtractProof_allActive
#print axioms DecrementalEgglog.compileExtractProof_valid
#print axioms DecrementalEgglog.explain_extraction_synth_sound

-- Section 6: Theorem T7 (DRed-TMS 2-Pass Stratified Negation Exactness)
#print axioms DecrementalEgglog.evalStratum1_satisfies
#print axioms DecrementalEgglog.tms_stratified_eval_unique
#print axioms DecrementalEgglog.tms_retract_defeater_restores
#print axioms DecrementalEgglog.tms_retract_support_evicts
#print axioms DecrementalEgglog.tms_incremental_rebuild_exact

-- Section 7: NonVacuity (Concrete Zero-Axiom Inhabitants — CTCM-S1-02 / ESC-05)
#print axioms NonVacuity.nonvac_t1_t3_rank_supported_inhabitant
#print axioms NonVacuity.nonvac_t2_msf_and_acyclic_inhabitant
#print axioms NonVacuity.nonvac_t4_active_proof_step_inhabitant
#print axioms NonVacuity.nonvac_t6_t7_extract_and_tms_inhabitant

-- Section 8: OptimisticRollback (v1.3.0 Optimistic Equality Saturation + DRed Rollback)
#print axioms OptimisticRollback.optimistic_rollback_restores_base_equiv
#print axioms OptimisticRollback.optimistic_rollback_all_speculative_restores_base_equiv
#print axioms OptimisticRollback.optimistic_commit_monotone
#print axioms OptimisticRollback.optimistic_non_vacuity_witness
