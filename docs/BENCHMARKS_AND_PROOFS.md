# DRed-CC v2 (`dred-egglog`) Formal Proofs & Microbenchmarks

Companion verification and benchmark reference to [`../README.md`](../README.md). Repository layout and Go API examples live in [`ARCHITECTURE.md`](ARCHITECTURE.md).

## Kernel-Checked Formalization (`lean/` & `formal/`)

- `lean/` (`DecrementalEgglog.lean`, `OptimisticRollback.lean`, `Spec/EclearSpec.lean`, `EclearProofs.lean`, `Spec/SlottedDRedSpec.lean`, `SlottedDRed.lean`): **49 zero-axiom flagship theorems** (19 in `DecrementalEgglog` mirrored byte-exact in `formal/DecrementalEgglog.lean` covering **T1–T4**, **T6a–d**, **T7a–d**; 3 in `OptimisticRollback`; 19 in `EclearProofs` for `arXiv:2612.04180`; and 8 pinned out of **28 zero-axiom theorems** in `SlottedDRed` for `arXiv:2609.03998`) — all verified in pure `Init`-only Lean `4.37.0` with **literally zero axioms** (`permitted_axioms = []`, `does not depend on any axioms` across all 161 declarations in `VerifyAxioms.lean`), pinned with `#guard_msgs` in `lean/Challenge.lean`, and replayed across `5/5` Palomar `KERNEL_PARANOID` kernels (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`) plus Kernel #6 (`#trusted_closure`) and Kernel #7 (`QED_LEAF`).
- `lean/neg/neg_01..neg_13.lean` (14 files, plus 4 legacy `formal/neg_*.lean` controls): 14 paired failing negative `.lean` controls verified to fail Lean `4.37.0` kernel elaboration (`exit code != 0`).
- `lean/Emit{GoldenVectors,EclearGolden,SlottedGolden}.lean` -> `artifacts/{golden_vectors,eclear_golden_vectors,slotted_golden_vectors}.json`: **148 executable canonical Lean witnesses** (20 DRed + 64 Eclear + 64 balanced Slotted accept/reject) verified `100%` bit-exact (`0` mismatches, Pearson `r = 1.0`) against live Go (`golden_vectors_test.go`, `eclear_extract_test.go`, `slotted_dred_test.go`).
- `formal/z3_proof_dred_cc.py`: 7 `UNSAT` theorems (T1–T7 incl. Skolem `termRank` T5, extraction T6, and stratified TMS T7) + 8 explicit `SAT` counterexample witnesses (`CE-1a`, `CE-1b`, `CE-1d`, `CE-4c`, `CE-Skolem`, `CE-6`, `CE-7a`, `CE-7b`).

### Verification & Scope Matrix

| Claim / Theorem | Formal Engine | Scope | Audit Status |
| :--- | :--- | :--- | :--- |
| **T1** (`well_founded_no_ghosts`) | Lean 4.37.0 (`Init`, `5/5` Palomar) | Universal over arbitrary $`\alpha`$ | Literally zero axioms (`#guard_msgs` pinned) |
| **T2a–e** (`msf_*_bottleneck_iff`, `relink_preserves_*`) | Lean 4.37.0 (`Init`, `5/5` Palomar) | Universal over arbitrary $`V`$ | Literally zero axioms (`#guard_msgs` pinned) |
| **T3** (`dred_cc_sandwich`, `decremental_exactness_pointwise`) | Lean 4.37.0 (`Init`, `5/5` Palomar) | Universal over arbitrary poset $`(D, \le)`$ | Literally zero axioms (`#guard_msgs` pinned) |
| **T4a–c** (`forest_simple_walk_unique`, `proofStep_eval_sound`, `extract_surviving_forest_proof`) | Lean 4.37.0 (`Init`, `5/5` Palomar) | Universal over acyclic forests, cutoff $`t`$ | Literally zero axioms (`#guard_msgs` pinned) |
| **T6a–d** (`strict_superior_no_ghost_costs`, `knuth_fixpoint_globally_optimal`, `dred_extract_exact_optimum`, `explain_extraction_synth_sound`) | Lean 4.37.0 (`Init`, `5/5` Palomar) | Universal over active e-graphs & strictly-superior costs | Literally zero axioms (`#guard_msgs` pinned) |
| **T7a–d** (`tms_stratified_eval_unique`, `tms_retract_defeater_restores`, `tms_retract_support_evicts`, `tms_incremental_rebuild_exact`) | Lean 4.37.0 (`Init`, `5/5` Palomar) | Universal over converged Stratum-0 & 2-pass negation | Literally zero axioms (`#guard_msgs` pinned) |
| **T9** (`EclearProofs.*`, 19 thms) | Lean 4.37.0 (`Init`, Palomar + K6/K7) | Universal over finite B-hypergraphs (`arXiv:2612.04180`) | Literally zero axioms (`#guard_msgs` pinned, `0` smuggled) |
| **T10** (`SlottedDRed.*`, 28 thms, 8 pinned) | Lean 4.37.0 (`Init`, Palomar + K6/K7) | Universal over slot perms, terms & DRed graphs (`arXiv:2609.03998`) | Literally zero axioms (`#guard_msgs` pinned, `0` smuggled) |
| **Negative Controls** (`lean/neg/neg_01..neg_13.lean`, 14 files) | Lean 4.37.0 (`Init`) | Invariant-violating claims (T1–T10, Eclear, SlottedDRed) | All 14 fail kernel checking (`exit 1`) |
| **T1–T7 + 8 Counterexamples** | Z3 5.5.0 | Bounded ($`N=6/4, V=5`$) + universal Skolem/poset | 7 `UNSAT` + 8 `SAT` witnesses (`exit 0`) |
| **Go Engine, Extractor, Eclear, Slotted, Dual CLIs & Golden Vectors** | Go 1.27.4 + Lean 4.37.0 | Tier-S/L, DRed-Extract, Eclear, SlottedDRed, 148 vectors, 4/4 mutants | All unit, oracle, fuzz, SIMD, `-race`, & `PureInit437` tests pass |

## Measured Microbenchmarks

Measured on AMD Ryzen 7 9800X3D (Windows 11 `windows/amd64`, Go 1.27.4, `-p 2 -benchmem -benchtime=250ms`):

| Benchmark | Variant | Latency | Alloc Bytes | Allocs |
| :--- | :--- | ---: | ---: | ---: |
| Body-Only No-Op (300 files) | Full Rebuild | 3,078.6 us | 524,945 B | 5,456 |
| Body-Only No-Op (300 files) | **DRed-CC v2** | **0.86 us** (3,597x) | **312 B** | **6** |
| 1-File Leaf Edit (50 files) | Full Rebuild | 456.4 us | 80,431 B | 949 |
| 1-File Leaf Edit (50 files) | **DRed-CC v2** | **4.06 us** (112.6x) | **1,930 B** | **12** |
| 1-File Leaf Edit (300 files) | Full Rebuild | 3,061.6 us | 525,164 B | 5,465 |
| 1-File Leaf Edit (300 files) | **DRed-CC v2** | **3.61 us** (847.1x) | **1,768 B** | **12** |
| 1-File Leaf Edit (1,500 files) | Full Rebuild | 19,112.7 us | 6,601,064 B | 69,053 |
| 1-File Leaf Edit (1,500 files) | Naive DRed + UF Reset | 17,370.0 us | 6,558,836 B | 69,043 |
| 1-File Leaf Edit (1,500 files) | **DRed-CC v2** | **3.64 us** (5,250.7x) | **1,735 B** | **12** |
| Giant Class Leaf Peel ($`\lvert C \rvert = 1{,}000`$) | Full Rebuild | 3,683.0 us | 569,147 B | 7,047 |
| Giant Class Leaf Peel ($`\lvert C \rvert = 1{,}000`$) | Tier-S Only | 10.03 us | 13,350 B | 12 |
| Giant Class Leaf Peel ($`\lvert C \rvert = 1{,}000`$) | **Tier-L LCT+ETT** | **2.02 us** (1,827.8x) | **887 B** | **10** |
| Proof Extraction (2-level congr., post-retract) | `ExplainDAG` | **1.28 us** | 4,600 B | 27 |
| Proof Extraction + Lean 4 Emission | `ExplainDAG + EmitLeanProof` | **9.39 us** | 10,904 B | 230 |
| Tier-L Post-Swap Proof Extraction ($`\lvert C \rvert = 100`$) | `ExplainDAG` | **8.09 us** | 24,408 B | 45 |

### Incremental Proof-Carrying Extraction (`DRed-Extract`, Go 1.27.4, `CGO_ENABLED=0`, 3-round median, `-benchtime=500ms`)

| Benchmark | Variant | Latency | Alloc Bytes | Allocs |
| :--- | :--- | ---: | ---: | ---: |
| 1-File Leaf Edit + Extract (1,500 files) | Full Knuth Rebuild (`ext.Rebuild()`) | 280.11 us | 68,438 B | 2,107 |
| 1-File Leaf Edit + Extract (1,500 files) | **Incremental `DRed-Extract`** | **4.89 us** (57.3x) | **1,309 B** | **10** |
| Giant Tier-L Peel + Extract ($`\lvert C \rvert = 1{,}000`$) | Full Knuth Rebuild (`ext.Rebuild()`) | 50.79 us | 1,163 B | 9 |
| Giant Tier-L Peel + Extract ($`\lvert C \rvert = 1{,}000`$) | **Incremental `DRed-Extract`** | **1.68 us** (30.2x) | **1,204 B** | **9** |
| Synthesized Post-Retract Extraction Proof | `ExplainExtraction` | **1.37 us** | **4,248 B** | **26** |
| Synthesized Post-Retract Extraction + Lean 4 Emit | `ExplainExtraction + EmitLeanProof` | **9.04 us** | **10,296 B** | **200** |

### Decremental Slotted α-Symmetry E-Graphs (`v1.4.0`, `arXiv:2609.03998`, Go 1.27.4, 256 Classes, 3-round median)

| Benchmark | Variant | Latency | Alloc Bytes | Allocs |
| :--- | :--- | ---: | ---: | ---: |
| `BenchmarkSlottedDRedDeleteVsRebuild` (256 classes) | `Full_RebuildSlottedFromBase` | 6,329.42 us | 3,624,388 B | 100,611 |
| `BenchmarkSlottedDRedDeleteVsRebuild` (256 classes) | **`Incremental_DeleteSlotEdge`** | **101.28 us** (62.5x) | **45,673 B** (-98.7%) | **1,252** (-98.8%) |

See [`SLOTTED_DRED_v1_4.md`](SLOTTED_DRED_v1_4.md) for the 28 zero-axiom `SlottedDRed` Lean 4.37.0 theorems, `neg_12`/`neg_13` controls, `64/64` golden parity, and `4/4` TempDir BugInjection mutants.

## Reproducing All Checks

```powershell
# 1. Go static analysis and full unit / oracle / Lean-emitter test suite
go vet ./...
go test -p 2 -parallel 2 -count=1 ./...

# 2. Race detector (requires CGO_ENABLED=1 and a C toolchain such as gcc / w64devkit on Windows)
go test -race -p 2 -parallel 2 -count=1 ./...

# 3. Kernel-check pure Init-only Lean 4.37.0 Lake/Palomar project (expect exit 0, 0 axioms)
Push-Location lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
# 4. Verify all 14 failing negative Lean controls (expect exit != 0 on each)
Get-ChildItem neg\neg_*.lean | ForEach-Object { lake env lean -D warningAsError=true -D warn.sorry=true $_.FullName }
Pop-Location

# 5. Run Z3 formal proofs + counterexample falsification suite (expect exit 0)
$env:PYTHONUTF8 = '1'
python formal/z3_proof_dred_cc.py

# 6. Verify archival file integrity manifest
sha256sum -c SHA256SUMS.txt

# 7. Lightweight microbenchmarks
go test -p 2 -run=^$ -bench='BenchmarkDecEgglog_1|BenchmarkDecEgglog_2|BenchmarkDecEgglog_4_GiantClassAndAlphaSweep/LeafPeel|BenchmarkExplainDAG' -benchmem -benchtime=250ms ./...
```
