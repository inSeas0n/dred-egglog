# DRed-CC v2 (`dred-egglog`) Formal Proofs & Microbenchmarks

Companion verification and benchmark reference to [`../README.md`](../README.md). Repository layout and Go API examples live in [`ARCHITECTURE.md`](ARCHITECTURE.md).

## Kernel-Checked Formalization (`formal/`)

- `formal/DecrementalEgglog.lean`: 15 theorems covering **T1** (Well-Founded No-Ghosts), **T2** (Rank-MSF Bottleneck Optimality, Cycle Property, and Cut Re-Linking Preservation), **T3** (Knaster–Tarski DRed-CC Sandwich: $`S_1 \le S^{\ast} \Rightarrow \mathrm{lfp}_{\ge S_1}(T) = S^{\ast}`$), **T4** (Decremental Proof-Path Uniqueness and Active-Hypothesis Interpreter Soundness), and **T6** (Strictly-Superior Decremental Cost Extraction No-Ghost-Cost Well-Foundedness, Knuth Fixpoint Global Optimality, Exact Optimum Characterization, and Synthesized Proof Soundness) — all verified in pure `Init`-only Lean 4 (`v4.36.0` & `v4.37.0`) with **literally zero axioms** (`does not depend on any axioms`).
- `formal/neg_retracted_edge.lean`, `formal/neg_non_msf_cycle.lean`, `formal/neg_ghost_cycle_rank.lean`, `formal/neg_ghost_cost_cycle.lean`: 4 paired failing negative `.lean` controls verified to fail Lean 4 typechecking (`exit code 1`).
- `formal/z3_proof_dred_cc.py`: 6 `UNSAT` theorems (including Skolem `termRank` T5 and strictly-superior extraction T6) + 6 explicit `SAT` counterexample witnesses (`CE-1a`, `CE-1b`, `CE-1d`, `CE-4c`, `CE-Skolem`, `CE-6`).

### Verification & Scope Matrix

| Claim / Theorem | Formal Engine | Scope | Audit Status |
| :--- | :--- | :--- | :--- |
| **T1** (`well_founded_no_ghosts`) | Lean 4.36.0 (`Init`) | Universal over arbitrary $`\alpha`$ | Zero axioms (`#print axioms` clean) |
| **T2a–e** (`msf_*_bottleneck_iff`, `relink_preserves_*`) | Lean 4.36.0 (`Init`) | Universal over arbitrary $`V`$ | Zero axioms (`#print axioms` clean) |
| **T3** (`dred_cc_sandwich`, `decremental_exactness_pointwise`) | Lean 4.36.0 (`Init`) | Universal over arbitrary poset $`(D, \le)`$ | Zero axioms (`#print axioms` clean) |
| **T4a–c** (`forest_simple_walk_unique`, `proofStep_eval_sound`, `extract_surviving_forest_proof`) | Lean 4.36.0 / 4.37.0 (`Init`) | Universal over acyclic forests, cutoff $`t`$ | Zero axioms (`#print axioms` clean) |
| **T6a–d** (`strict_superior_no_ghost_costs`, `knuth_fixpoint_globally_optimal`, `dred_extract_exact_optimum`, `explain_extraction_synth_sound`) | Lean 4.36.0 / 4.37.0 (`Init`) | Universal over active e-graphs & strictly-superior costs | Zero axioms (`#print axioms` clean) |
| **Negative Controls** (`formal/neg_*.lean`, 4 files) | Lean 4.36.0 / 4.37.0 (`Init`) | Invariant-violating claims (incl. T6 0-cost cycle) | All 4 fail typechecking (`exit 1`) |
| **T5** (Skolem `termRank`) + **T6** (Extraction) + Bounded T1–T4 + 6 CEs | Z3 5.4.1 | Bounded ($`N=6/4, V=5`$) + universal Skolem/poset | 6 `UNSAT` + 6 `SAT` witnesses (`exit 0`) |
| **Go Engine, Extractor & Emitter** | Go 1.27.4 + Lean 4 | Tier-S, Tier-L, B/F, CB, DRed-Extract, Lean mutations | All unit, oracle, 10k-step, fuzz, SIMD, & `-race` tests pass |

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

## Reproducing All Checks

```powershell
# 1. Go static analysis and full unit / oracle / Lean-emitter test suite
go vet ./...
go test -p 2 -parallel 2 -count=1 ./...

# 2. Race detector (requires CGO_ENABLED=1 and a C toolchain such as gcc / w64devkit on Windows)
go test -race -p 2 -parallel 2 -count=1 ./...

# 3. Kernel-check pure Init-only Lean 4.36.0 theorems (expect exit 0, zero axioms)
lean -D warningAsError=true -D warn.sorry=true formal/DecrementalEgglog.lean

# 4. Verify paired failing negative Lean controls (expect exit 1 on each)
lean -D warningAsError=true -D warn.sorry=true formal/neg_retracted_edge.lean
lean -D warningAsError=true -D warn.sorry=true formal/neg_non_msf_cycle.lean
lean -D warningAsError=true -D warn.sorry=true formal/neg_ghost_cycle_rank.lean
lean -D warningAsError=true -D warn.sorry=true formal/neg_ghost_cost_cycle.lean

# 5. Run Z3 formal proofs + counterexample falsification suite (expect exit 0)
$env:PYTHONUTF8 = '1'
python formal/z3_proof_dred_cc.py

# 6. Verify archival file integrity manifest
sha256sum -c SHA256SUMS.txt

# 7. Lightweight microbenchmarks
go test -p 2 -run=^$ -bench='BenchmarkDecEgglog_1|BenchmarkDecEgglog_2|BenchmarkDecEgglog_4_GiantClassAndAlphaSweep/LeafPeel|BenchmarkExplainDAG' -benchmem -benchtime=250ms ./...
```
