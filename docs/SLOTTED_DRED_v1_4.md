# Decremental Slotted α-Symmetry E-Graphs (`dred-egglog v1.4.0`)

Version `v1.4.0` extends `dred-egglog` with **Decremental Slotted α-Symmetry E-Graphs**, uniting slotted e-graph symmetry groups (`arXiv:2609.03998`) and B-hypergraph removable-cycle pruning (`arXiv:2612.04180`) with provenance-tagged Delete-and-Rederive (DRed) symmetry retraction, capture-avoiding alpha-renaming, canonical least-orbit hashing, and exact optimistic speculative rollback.

## Formalization Architecture (`lean/Spec/SlottedDRedSpec.lean` + `lean/SlottedDRed.lean`)

Following the strict Palomar Kernel #6 (`#trusted_closure`) Tier-1 separation and Kernel #7 (`QED_LEAF`) execution-boundary invariants:

- **Tier-1 Specification (`lean/Spec/SlottedDRedSpec.lean`):** Contains 100% of statement-level definitions (`SlotPerm`, `applyPerm`, `permComp`, `permInv`, `isBijection`, `canonPerm`, `SlottedTerm`, `effSupport`, `replaceSlot`, `renameSlot`, `SymEdge`, `SlotOp`, `SlottedEGraph`, `SlottedWf`, `dredDeleteSlotEdge`, `rebuildSlotted`, `removeEdge`, `activeSymmetries`, `canonOrbit`, `applySpeculative`, `rollbackSlotted`, `SlottedGoldenVector`, plus concrete non-vacuity and BugInjection mutant fixtures). Zero `partial`, zero `unsafe`, zero `extern`, zero `@[implemented_by]`, zero `initialize`, zero nested inductives.
- **Pure-Theorem Proofs (`lean/SlottedDRed.lean`):** Contains **28 public theorems** and **0 definitions** (`0` smuggled constants under `--strict-spec-only`), every single theorem verified in Pure-`Init` Lean `4.37.0` with **literally zero axioms** (`permitted_axioms = []` — zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`, zero `native_decide`):
  1. **Finite Slot Permutation Group Algebra (12 theorems):** `applyPerm_id`, `applyPerm_permComp`, `permComp_assoc`, `permInv_involutive`, `isBijection_id`, `isBijection_permInv`, `isBijection_permComp`, `permInv_left_inv`, `permInv_right_inv`, `isBijectionB_iff`, `applyPerm_canonPerm`, `canonPerm_eq_of_permEquiv`.
  2. **Slotted Term Equivariance & Capture-Avoiding Alpha-Renaming (4 theorems):** `applyPermToTerm_id`, `applyPermToTerm_comp`, `applyPermToTerm_inv_left`, `slot_rename_no_capture` (`effSupport (renameSlot t sOld sNew) = replaceSlot (effSupport t) sOld sNew`).
  3. **Incremental DRed Symmetry Retraction (4 theorems):** `dred_slot_delete_matches_rebuild` (`activeSymmetries (dredDeleteSlotEdge g e) = activeSymmetries (rebuildSlotted (removeEdge g e))`), `dred_slot_delete_preserves_wf`, `dred_slot_delete_unaffected_class`, `dred_slot_delete_seq_matches_rebuild`.
  4. **Subgroup Soundness & Canonical Least-Orbit Invariance (4 theorems):** `subgroup_closure_contains_id`, `subgroup_closure_all_bijective`, `canonOrbit_invariant_under_surviving_sym` (`canonOrbit g c (applyPermToTerm π t) = canonOrbit g c t`), `canonOrbit_idempotent`.
  5. **Optimistic Speculative Rollback, Non-Vacuity & Mutant Disproofs (4 theorems):** `optimistic_slot_rollback_exact` (`rollbackSlotted (applySpeculative g ops) = g`), `optimistic_slot_commit_preserves_wf`, `slotted_non_vacuity_witness`, `slotted_disproof_mutants_m01_to_m04`.
- **Negative Controls (`lean/neg/`):**
  - `lean/neg/neg_12_stale_symmetry_after_delete.lean`: invokes `dredDeleteSlotEdgeMutantM01` and fails closed (`exit 1`) in the Lean 4.37.0 kernel.
  - `lean/neg/neg_13_slot_alpha_capture.lean`: invokes `renameSlotMutantM03` and fails closed (`exit 1`) in the Lean 4.37.0 kernel.

## Zero-Dependency Go Runtime, Differential Parity & BugInjection Mutants

- **Pure-Go Implementation (`slotted_dred.go`, `go.mod` `0` external deps):** Maintains per-class edge slices (`classEdges`), reverse provenance index (`edgeToClasses`), cached canonical sorted symmetry subgroups (`classSyms`), and speculative touched-class sets (`specTouched`). `DeleteSlotEdge(edgeID)` recomputes strictly the affected class(es) (`O(1)` classes touched) instead of rebuilding all active classes.
- **64/64 Balanced Lean↔Go Golden Vectors (`lean/EmitSlottedGolden.lean` → `artifacts/slotted_golden_vectors.json`):** 32 accept + 32 reject cases across `subgroup_retraction`, `canon_orbit`, `alpha_rename`, and `speculative_rollback`, verified bit-exact (`checked=64`, `agreement_rate=1.000000`, `Pearson r=1.000000`) plus 1,000 randomized differential trials against `RebuildSlottedFromBase` in `slotted_dred_test.go`.
- **4/4 Isolated `TemporaryDirectory()` BugInjection Mutants (`mutants/slotted/`, `scripts/verify_slotted_mutants.py`):**
  - `m01_stale_sym_after_delete.diff` → `PASS_BUG_CAUGHT` (`WITNESS_SLOTTED_M01`)
  - `m02_noncanonical_orbit_hash.diff` → `PASS_BUG_CAUGHT` (`WITNESS_SLOTTED_M02`)
  - `m03_alpha_capture_free_slot.diff` → `PASS_BUG_CAUGHT` (`WITNESS_SLOTTED_M03`)
  - `m04_ghost_sym_survives_rollback.diff` → `PASS_BUG_CAUGHT` (`WITNESS_SLOTTED_M04`)
  - Tampered `slotted_golden_vectors.json` negative control → `PASS_TAMPERED_REJECTED` (`FAIL_PARITY_MISMATCH`).

## Measured Benchmark (`BenchmarkSlottedDRedDeleteVsRebuild`, 256 Classes, Go 1.27.4, Ryzen 7 9800X3D)

| Variant (`-benchmem -count=3` median) | Latency | Alloc Bytes | Allocs | Speedup vs Rebuild |
| :--- | ---: | ---: | ---: | ---: |
| `Full_RebuildSlottedFromBase` | `6,329.42 µs` | `3,624,388 B` | `100,611` | `1.0×` |
| **`Incremental_DeleteSlotEdge`** *(incl. re-insert + delete cycle)* | **`101.28 µs`** | **`45,673 B`** | **`1,252`** | **`62.5×` faster (`-98.7%` bytes / `-98.8%` allocs)** |

## References

1. Guanxuan Wu and Allison Sullivan (2026). *Typed Flexible-Arity Slotted E-Graphs: A Soundness Construction and an Alloy Case Study*. arXiv preprint [arXiv:2609.03998](https://arxiv.org/abs/2609.03998).
2. Bin Sun, Jing Ye, and Huawei Li (2026). *Not All E-Graph Cycles Are Equal: Identifying Removable Cycles for Extraction*. arXiv preprint [arXiv:2612.04180](https://arxiv.org/abs/2612.04180).
3. Jordan D. Endres (2026). *Proof-Carrying Decremental Egglog (DRed-CC v2): Well-Founded Rank-MSF Connectivity, Zero-Ghost Proof Extraction, and Pure Init-Only Lean 4 Certificate Emission*. Zenodo Concept DOI [10.5281/zenodo.25168014](https://doi.org/10.5281/zenodo.25168014).
