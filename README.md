<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="DRed-CC v2: Proof-Carrying Decremental Egglog — 5,250.7x Faster 1,500-File Leaf Edit, 11 Zero-Axiom Init-Only Lean 4.36.0 Theorems, 5 UNSAT + 5 SAT Z3 Controls, Zero External Go Dependencies" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://doi.org/10.5281/zenodo.25168015"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.25168015.svg" alt="Zenodo DOI v1.0.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25168014"><img src="https://img.shields.io/badge/Zenodo%20Concept-10.5281%2Fzenodo.25168014-blue?style=flat-square" alt="Zenodo Concept DOI"></a>
  <a href="https://github.com/inSeas0n/dred-egglog/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/dred-egglog/ci.yml?branch=main&style=flat-square&label=CI" alt="CI Status"></a>
  <a href="https://orcid.org/0009-0007-1081-324X"><img src="https://img.shields.io/badge/ORCID-0009--0007--1081--324X-a6ce39?style=flat-square&logo=orcid&logoColor=white" alt="ORCID"></a>
  <a href="https://jordanendres.com/systems#dred-egglog"><img src="https://img.shields.io/badge/Showcase-jordanendres.com-7472fe?style=flat-square" alt="Systems Showcase"></a>
  <a href="LICENSE-MIT"><img src="https://img.shields.io/badge/Code-MIT-3085ff?style=flat-square" alt="Code License: MIT"></a>
  <a href="LICENSE-PAPER-CCBY4"><img src="https://img.shields.io/badge/Paper-CC--BY--4.0-8b5cf6?style=flat-square" alt="Paper License: CC-BY-4.0"></a>
</p>

# DRed-CC v2: Proof-Carrying Decremental Egglog

A zero-dependency Go implementation of **Proof-Carrying Decremental Egglog (DRed-CC v2)** with adaptive two-tier Rank-MSF dynamic connectivity (Tier-S array forest + Tier-L Link-Cut Trees / Euler-Tour Trees), rank-stratified well-founded Delete-and-Rederive over congruence closure, zero-ghost proof DAG extraction (`Explain` / `ExplainDAG`), pure `Init`-only Lean 4.36.0 certificate emission (`EmitLeanProof`), and kernel-checked Lean 4 + Z3 formal proofs.

## Highlights

- **Zero External Go Dependencies**: Pure Go standard library (`go.mod` has zero `require` entries).
- **Zero-Ghost Decremental Proof Extraction (`ExplainDAG`)**: Every edge in the Rank-MSF stores full provenance (`EdgeID`, `Kind`, `RuleName`, `AxiomID`, `Epoch`, endpoints, operator, congruence children). After arbitrary out-of-order retractions (`Retract` / `DeleteFile` / `ApplyFileEdits`), `ExplainDAG(a, b)` extracts a minimal, cycle-free, topologically sorted witness DAG using strictly surviving edges (with recursive rank-bounded congruence and rule-premise expansion), returning `ErrInactiveTerm` for inactive/unknown terms and `ErrDisconnected` when disconnected.
- **Pure `Init`-Only Lean 4.36.0 Proof Emission (`EmitLeanProof`)**: Compiles any extracted `ProofDAG` into a standalone term-mode Lean 4.36.0 certificate (zero Mathlib, zero tactics, zero `sorry`, `#print axioms` clean: `does not depend on any axioms`) over explicit surviving axiom hypotheses via `Eq.refl`, `Eq.symm`, `Eq.trans`, `congrArg`, and `congr`.
- **Kernel-Checked Formalization (`formal/`)**:
  - `formal/DecrementalEgglog.lean`: 11 theorems covering **T1** (Well-Founded No-Ghosts), **T2** (Rank-MSF Bottleneck Optimality, Cycle Property, and Cut Re-Linking Preservation), **T3** (Knaster–Tarski DRed-CC Sandwich: $`S_1 \le S^{\ast} \Rightarrow \mathrm{lfp}_{\ge S_1}(T) = S^{\ast}`$), and **T4** (Decremental Proof-Path Uniqueness and Active-Hypothesis Interpreter Soundness) — all verified in pure `Init`-only Lean 4.36.0 with **literally zero axioms** (`does not depend on any axioms`).
  - `formal/neg_retracted_edge.lean`, `formal/neg_non_msf_cycle.lean`, `formal/neg_ghost_cycle_rank.lean`: paired failing negative `.lean` controls verified to fail Lean 4 typechecking (`exit code 1`).
  - `formal/z3_proof_dred_cc.py`: 5 `UNSAT` theorems (including Skolem `termRank` T5) + 5 explicit `SAT` counterexample witnesses (`CE-1a`, `CE-1b`, `CE-1d`, `CE-4c`, `CE-Skolem`).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/dred-arch-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/dred-arch-light.svg">
    <img alt="DRed-CC v2 Decremental Egglog Architecture and Measured Go 1.27.4 Speedups up to 5,250.7x" src="assets/dred-arch-light.svg" width="100%">
  </picture>
</p>

## Repository Layout

| Path | Description |
| :--- | :--- |
| `types.go` | Core IDs, `Rule`, `FileSnapshot`, `EdgeProvenance`, `ProofStep`, `ProofDAG` |
| `connectivity.go` | Adaptive Two-Tier Rank-MSF connectivity manager (Tier-S stamped BFS + Tier-L promotion/demotion) with per-edge provenance |
| `tierl_lct.go` | Tier-L Sleator–Tarjan Link-Cut Tree (`lctNode`, `lctPathEdges`) and Treap Euler-Tour Tree (`ettNode`, `ComponentHeader`) |
| `buckets.go` | Doubly-linked canonical signature buckets for $`O(1)`$ congruence lookup and removal |
| `engine.go` | Rank-stratified WF-DRed-CC saturation, `Explain`, `Retract`, `DeleteFile`, `IsEdgeAlive`, `SurvivingBaseAxioms` |
| `proof.go` | `ExplainDAG`, rank-bounded congruence/rule expansion, `VerifyStructure`, `ValidateProofDAG` |
| `lean_emit.go` | Pure `Init`-only Lean 4.36.0 emitter (`EmitLeanProof`), `FindLeanBinary`, `VerifyLeanProof` |
| `proof_explain_test.go` | Diamond retractions, Lean mutation negative controls, CE-1a/1b, Tier-L swaps, differential oracle, fuzz & proof benchmarks |
| `adversarial_test.go`, `egglog_regression_test.go`, `fuzz_test.go`, `oracle_test.go`, `bench_test.go` | Adversarial CE regressions, quotient-isomorphism differential oracle, 10k-step metamorphic fuzzer & 5-regime benchmarks |
| `formal/DecrementalEgglog.lean` | Pure `Init`-only Lean 4.36.0 formalization of Theorems T1, T2, T3, T4 (11 theorems, zero axioms) |
| `formal/neg_*.lean` | 3 paired failing negative controls (`neg_retracted_edge`, `neg_non_msf_cycle`, `neg_ghost_cycle_rank`) |
| `formal/z3_proof_dred_cc.py` | Z3 verification suite (5 `UNSAT` theorems + 5 `SAT` counterexamples) |
| `paper/main.tex` | Technical manuscript source separating Lean 4, Z3, and empirical Go measurements (`CC-BY-4.0`) |
| `.github/workflows/ci.yml` | Ubuntu CI verifying LF/SHA-256 integrity, Lean 4.36.0 proofs + negative controls, `go vet` / `go test -race`, and Z3 |
| `CITATION.cff`, `.zenodo.json`, `codemeta.json`, `SHA256SUMS.txt` | Archival citation metadata and LF-normalized SHA-256 manifest of all tracked repository files |

## Quickstart (Go API)

```go
e := egglog.NewEngine(egglog.Config{
    PromoteThreshold:   64,
    DemoteThreshold:    32,
    CircuitBreakerFrac: 0.35,
})

a := e.InternConst(1, "a")
b := e.InternConst(1, "b")
c := e.InternConst(1, "c")
fa := e.InternApp(2, a)
fc := e.InternApp(2, c)

// File 1 asserts a ~ b and b ~ c; File 2 asserts shortcut a ~ c.
e.ApplyFileEdits(nil, map[egglog.FileID]egglog.FileSnapshot{
    1: {Terms: []egglog.RawID{a, b, c, fa, fc}, Unions: []egglog.UnionPair{{a, b}, {b, c}}},
    2: {Unions: []egglog.UnionPair{{a, c}}},
})

// Retract File 2 (out-of-order deletion).
e.Retract(2)

// Extract zero-ghost congruence + transitivity proof DAG over surviving edges only.
dag, err := e.ExplainDAG(fa, fc)
if err != nil {
    panic(err)
}

// Emit standalone pure Init-only Lean 4.36.0 proof certificate.
leanSrc, err := egglog.EmitLeanProof(dag, egglog.LeanEmitOptions{
    TheoremName: "fa_eq_fc",
})
if err != nil {
    panic(err)
}

// Verify directly with local `lean` (zero Mathlib, zero sorryAx).
res, err := egglog.VerifyLeanProof(leanSrc)
if err != nil {
    panic(err)
}
_ = res
```

## Verification & Scope Matrix

| Claim / Theorem | Formal Engine | Scope | Audit Status |
| :--- | :--- | :--- | :--- |
| **T1** (`well_founded_no_ghosts`) | Lean 4.36.0 (`Init`) | Universal over arbitrary $`\alpha`$ | Zero axioms (`#print axioms` clean) |
| **T2a–e** (`msf_*_bottleneck_iff`, `relink_preserves_*`) | Lean 4.36.0 (`Init`) | Universal over arbitrary $`V`$ | Zero axioms (`#print axioms` clean) |
| **T3** (`dred_cc_sandwich`, `decremental_exactness_pointwise`) | Lean 4.36.0 (`Init`) | Universal over arbitrary poset $`(D, \le)`$ | Zero axioms (`#print axioms` clean) |
| **T4a–c** (`forest_simple_walk_unique`, `proofStep_eval_sound`, `extract_surviving_forest_proof`) | Lean 4.36.0 (`Init`) | Universal over acyclic forests, cutoff $`t`$ | Zero axioms (`#print axioms` clean) |
| **Negative Controls** (`formal/neg_*.lean`, 3 files) | Lean 4.36.0 (`Init`) | Invariant-violating claims | All 3 fail typechecking (`exit 1`) |
| **T5** (Skolem `termRank`) + Bounded T1–T4 + 5 CEs | Z3 5.4.1 | Bounded ($`N=6, V=5`$) + universal Skolem/poset | 5 `UNSAT` + 5 `SAT` witnesses (`exit 0`) |
| **Go Engine & Emitter** | Go 1.27.4 + Lean 4.36.0 | Tier-S, Tier-L, B/F, CB, Lean mutations | All unit, oracle, fuzz, & negative mutation tests pass |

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
lean formal/neg_retracted_edge.lean
lean formal/neg_non_msf_cycle.lean
lean formal/neg_ghost_cycle_rank.lean

# 5. Run Z3 formal proofs + counterexample falsification suite (expect exit 0)
$env:PYTHONUTF8 = '1'
python formal/z3_proof_dred_cc.py

# 6. Verify archival file integrity manifest
sha256sum -c SHA256SUMS.txt

# 7. Lightweight microbenchmarks
go test -p 2 -run=^$ -bench='BenchmarkDecEgglog_1|BenchmarkDecEgglog_2|BenchmarkDecEgglog_4_GiantClassAndAlphaSweep/LeafPeel|BenchmarkExplainDAG' -benchmem -benchtime=250ms ./...
```

## Author & AI Assistance Disclosure

**Jordan D. Endres** — Independent Researcher ([https://jordanendres.com](https://jordanendres.com), [jdendres93@gmail.com](mailto:jdendres93@gmail.com), ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X)).

- **Permanent Archival DOI (`v1.0.0`):** [`10.5281/zenodo.25168015`](https://doi.org/10.5281/zenodo.25168015) (Concept DOI: [`10.5281/zenodo.25168014`](https://doi.org/10.5281/zenodo.25168014); see [`CITATION.cff`](CITATION.cff)).

*AI Assistance Disclosure:* This work made use of **Gemini 4 Neon xHigh** AI assistance for Go implementation scaffolding, Lean 4 proof structuring, Z3 harness authoring, and manuscript preparation. All mathematical theorems, formal proofs, verification suites, and empirical benchmarks remain human-verified: all 11 theorems in `formal/DecrementalEgglog.lean` are kernel-checked in pure `Init`-only Lean 4.36.0 with zero axioms, all 3 negative controls fail typechecking as expected, all 10 Z3 checks pass, and the full Go unit, differential oracle, fuzzing, and live Lean emitter test suite passes deterministically.

*Affiliation Disclaimer:* This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.

## Licensing

- **Go library, tests, Lean 4 formal proofs, Z3 suite, and CI/metadata**: **MIT License** — Copyright (c) 2026 Jordan D. Endres. See [`LICENSE`](LICENSE) and [`LICENSE-MIT`](LICENSE-MIT).
- **Technical manuscript (`paper/`)**: **Creative Commons Attribution 4.0 International (CC-BY-4.0)** — see [`LICENSE-PAPER-CCBY4`](LICENSE-PAPER-CCBY4).
