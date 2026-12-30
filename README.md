<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="DRed-CC v2 (v1.5.0): Proof-Carrying Decremental, Online Incremental Eclear &amp; Slotted Egglog — 5,250.7x Leaf Speedup, 2,149x Dynamic Eclear Skip, 57.3x DRed-Extract, 62.5x Slotted DRed, 63 Flagship Zero-Axiom Lean 4.37.0 Theorems (Palomar 5/5 + K6/K7), 17 Negs, 212 Go Vectors, Dual Go CLIs, 7 UNSAT + 8 SAT Z3 Suite" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/dred-egglog/releases"><img src="https://img.shields.io/badge/Version-v1.5.0-3085ff?style=flat-square" alt="Version v1.5.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25168014"><img src="https://img.shields.io/badge/Concept_DOI-10.5281%2Fzenodo.25168014-3085ff?style=flat-square" alt="Concept DOI 10.5281/zenodo.25168014"></a>
  <a href="https://github.com/inSeas0n/dred-egglog/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/dred-egglog/ci.yml?branch=main&style=flat-square&label=CI" alt="CI"></a>
  <a href="LICENSE-MIT"><img src="https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-30b89b?style=flat-square" alt="Licenses: MIT and CC-BY-4.0"></a>
  <a href="https://jordanendres.com/systems#dred-egglog"><img src="https://img.shields.io/badge/Hub-jordanendres.com-7472fe?style=flat-square" alt="Systems Hub"></a>
  <a href="https://jordanendres.com/papers/dred-egglog.pdf"><img src="https://img.shields.io/badge/Preprint-7pp_PDF-0f9d58?style=flat-square" alt="7-Page Preprint PDF"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal & Tools](https://jordanendres.com/systems#dred-egglog) · Related: [`MathAbstract`](https://github.com/inSeas0n/MathAbstract) · [`kernelguard-frontier`](https://github.com/inSeas0n/kernelguard-frontier) · [`bpfcert-frontier`](https://github.com/inSeas0n/bpfcert-frontier) · [Agent Index](llms.txt) · [All 62+ Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# DRed-CC v2: `dred-egglog` (`v1.5.0`)

`dred-egglog` is a zero-dependency Go library and dual-CLI suite for **Proof-Carrying Decremental Egglog (DRed-CC v2)**. Version `v1.5.0` adds **Online Incremental & Decremental (`DRed`-Safe) Eclear-Fused Extraction** (`eclear_incremental.go`, Layer-2 cycle/domination pruning in `extract.go`, `lean/Spec/IncrementalEclearSpec.lean`, `lean/IncrementalEclearProofs.lean`, `arXiv:2612.04180`) atop Decremental Slotted α-Symmetry E-Graphs (`slotted_dred.go`, `lean/SlottedDRed.lean`, `arXiv:2609.03998`), static Eclear B-Hypergraph Removable-Cycle Pruning (`eclear_extract.go`, `lean/EclearProofs.lean`), Optimistic Equality Saturation with DRed rollback (`optimistic_eqsat.go`), two-tier Rank-MSF connectivity, incremental proof-carrying extraction (`DRed-Extract`), 2-pass stratified truth maintenance (`cmd/dred-tms`), and a `PureInit437` Lean 4.37.0 proof bridge (`cmd/dred-proof-cli`).

### Verified `v1.5.0` Matrix (Ryzen 7 9800X3D, Go 1.27.5)

| Subsystem / Gate | Baseline | **`dred-egglog v1.5.0`** | Verdict |
| :--- | :--- | :--- | :--- |
| **1-File Leaf Edit (1,500 files)** | Rebuild: `19,112.7 us` | **`3.64 us` (`1,735 B`)** | **`5,250.7×` faster** |
| **Giant Class Peel (`\|C\| = 1,000`)** | Rebuild: `3,683.0 us` | **Tier-L: `2.02 us` (`887 B`)** | **`1,827.8×` faster** |
| **WCOJ `CyclicTriangle` (`v4+simd`)** | `v1.0.0`: `76.57 ms` | **`5.22 ms` (`42` allocs)** | **`14.68×` faster** |
| **`DRed-Extract` Edit (1,500 files)** | Full Knuth: `280.11 us` | **`4.89 us` (`1,309 B`)** | **`57.3×` faster** |
| **Dynamic DRed-Eclear (`EclearMaintainer`)** | Batch `EclearPrune` / `EclearExtract` | **`2,149.2×` irrelevance · `5.37×` extract stream · `2.97×` shrink** | **`64/64` vectors · `4/4` mutants** |
| **Slotted DRed Delete (256 classes)** | Full Rebuild: `6,329.4 us` (`3.62 MB`) | **`101.3 us` (`45.7 KB`, `-98.8%` allocs)** | **`62.5×` faster · `4/4` mutants** |
| **Eclear B-Hypergraph Pruning** | `eclear_extract.go` + `EclearProofs.lean` | **64/64 golden parity · 19 zero-axiom thms** | **`arXiv:2612.04180`** |
| **Pure-Init Lean 4.37.0 (`lean/`)** | Palomar `5/5` + K6/K7 | **63 flagship thms (`189` audited decls) + 17 negs** | **`0` axioms (`[]`)** |
| **Go Golden Parity & Dual CLIs** | `artifacts/*golden_vectors.json` | **212 Lean witnesses (`0` mismatches, `r=1.0`)** | **`dred-proof-cli` + `dred-tms`** |
| **Z3 5.5.0 Proof Suite** | `formal/z3_proof_dred_cc.py` | **7 `UNSAT` (T1–T7) + 8 `SAT` (incl. CE-7a/b)** | **15/15 (`exit 0`)** |

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/dred-arch-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/dred-arch-light.svg">
    <img alt="DRed-CC v2 Decremental Egglog Architecture and Measured Go 1.27.4 Speedups up to 5,250.7x" src="assets/dred-arch-light.svg" width="100%">
  </picture>
</p>

## Unified `v1.5.0` Highlights

- **Online Incremental & Decremental DRed-Eclear (`eclear_incremental.go`, `extract.go`, `lean/Spec/IncrementalEclearSpec.lean`, `lean/IncrementalEclearProofs.lean`, `arXiv:2612.04180`):** Dual-layer dynamic removable-cycle pruning combining an Engine-attached rooted `EclearMaintainer` (Tier-1 `O(|Δ|)` irrelevance skips up to `2,149×`, Tier-2A/2B Knaster-Tarski monotone pure-shrink + dead-peel split-forest promotion, Tier-3A self-loop insert skips, revival cone + `0.35` circuit breaker, and cached CSR extraction up to `5.37×` faster) with Layer-2 retraction-safe self-loop & domination pruning enabled by default inside root-agnostic `Extractor` (`-21.4%` allocs, `DisableCyclePruning` opt-out) — certified by **14 literally zero-axiom** Pure-`Init` Lean `4.37.0` theorems (`63` total flagship theorems, `189/189` audited declarations), `64/64` dynamic Lean↔Go golden vectors (`r=1.0`), `60,000` randomized transition checks, `3` kernel-refuted negative controls (`neg_14..neg_16`), and `4/4` isolated `TemporaryDirectory()` Go BugInjection mutants (`mutants/incremental_eclear/`).

- **Decremental Slotted α-Symmetry E-Graphs (`slotted_dred.go`, `lean/Spec/SlottedDRedSpec.lean`, `lean/SlottedDRed.lean`, `arXiv:2609.03998`):** Provenance-tagged finite slot permutation groups with incremental DRed symmetry retraction (`62.5×` faster and `-98.8%` allocs vs full rebuild on 256-class graphs), canonical least-orbit hashing, capture-avoiding alpha-renaming, and exact optimistic speculative rollback — certified by **28 literally zero-axiom** Pure-`Init` Lean `4.37.0` theorems (`8` pinned in `Challenge.lean`, `0` smuggled constants under Kernel #6 `--strict-spec-only`, `0` Kernel #7 `QED_LEAF` violations), `64/64` balanced accept+reject Lean↔Go golden vectors (`r=1.0`), `1,000`-trial differential oracle, `2` kernel-refuted negative controls (`neg_12`, `neg_13`), and `4/4` isolated `TemporaryDirectory()` Go BugInjection mutants (`mutants/slotted/`). See [`docs/SLOTTED_DRED_v1_4.md`](docs/SLOTTED_DRED_v1_4.md).
- **Eclear B-Hypergraph Removable-Cycle Pruning (`eclear_extract.go`, `lean/Spec/EclearSpec.lean`, `lean/EclearProofs.lean`, `arXiv:2612.04180`):** Polynomial removable-cycle pruning preserving optimal DAG extraction cost with `19` zero-axiom Lean theorems, `64/64` golden vectors, and `3/3` negative controls (`neg_09..neg_11`).
- **Optimistic Equality Saturation with DRed Rollback (`optimistic_eqsat.go`, `lean/OptimisticRollback.lean`):** Speculative rewrite epochs supporting zero-resaturation commits and exact DRed rollback (`13` zero-axiom Lean theorems).
- **Zero-Axiom Palomar `5/5` + Kernel #6/#7 (`lean/`):** Self-contained Lean `4.37.0` Lake project (`permitted_axioms = []`, `0` Mathlib) uniting `63` flagship theorems (`T1–T4`, `T6`, `T7`, `OptimisticRollback`, `EclearProofs`, `SlottedDRed`, `IncrementalEclearProofs`) + `NonVacuity.lean` + `189/189` audited zero-axiom declarations in `VerifyAxioms.lean`.
- **`DRed-Extract` & `cmd/dred-proof-cli`:** Incremental strictly-superior cost extraction (`57.3×` speedup) synthesizing read-only `synth_*` `ProofDAG`s compiled via `PureInit437` into zero-axiom Lean `4.37.0` certificates over a bounded JSON stdin/stdout CLI.
- **Stratified Truth Maintenance (`cmd/dred-tms`):** Zero-dep CLI (`eval | verify-diff | version`) evaluating `active(x) := supported(x) && !defeated(x)` over converged Stratum-0 DRed-CC fixpoints, verified bit-exact against `RebuildFromBase` and `20` Lean golden vectors (`golden_vectors_test.go`).

## 60-Second Verification

```powershell
# 1. Go vet, race detector, AVX-512 SIMD & 212-vector golden parity (0 external deps)
go vet ./...
go test -race -p 2 -parallel 2 -count=1 ./...
$env:CGO_ENABLED='0'; $env:GOAMD64='v4'; $env:GOEXPERIMENT='simd'; go test -count=1 ./...

# 2. Pure-Init Lean 4.37.0 Palomar build (63 flagship / 189 audited 0-axiom decls), 212 golden vectors & 17 negs
Push-Location lean; lake build; lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean; lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean; lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean; lake env lean -D warningAsError=true -D warn.sorry=true --run EmitEclearGolden.lean; lake env lean -D warningAsError=true -D warn.sorry=true --run EmitSlottedGolden.lean; lake env lean -D warningAsError=true -D warn.sorry=true --run EmitIncrementalEclearGolden.lean; Pop-Location

# 3. 8/8 Go BugInjection mutants (Slotted + Incremental Eclear), Python parity suite, Z3 T1-T7 & SHA-256 audit
$env:PYTHONUTF8 = '1'; python scripts/verify_slotted_mutants.py; python scripts/verify_incremental_eclear_mutants.py; python -m pytest tests/ -v -p no:cacheprovider; python formal/z3_proof_dred_cc.py
sha256sum -c SHA256SUMS.txt
```

## Documentation & Citation

- [`docs/SLOTTED_DRED_v1_4.md`](docs/SLOTTED_DRED_v1_4.md) · [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/BENCHMARKS_AND_PROOFS.md`](docs/BENCHMARKS_AND_PROOFS.md) · [`formalization.yaml`](formalization.yaml) · [`comparator.json`](comparator.json) · [`paper/main.tex`](paper/main.tex) · [7-Page Preprint PDF](https://jordanendres.com/papers/dred-egglog.pdf) · [`llms.txt`](llms.txt) · [`AGENTS.md`](AGENTS.md) · [`SHA256SUMS.txt`](SHA256SUMS.txt)

<details>
<summary>BibTeX (dred-egglog v1.5.0 — Concept DOI)</summary>

```bibtex
@software{endres2026dredegglog,
  author    = {Jordan D. Endres},
  title     = {Proof-Carrying Decremental Egglog (DRed-CC v2): Well-Founded Rank-MSF Connectivity, Zero-Ghost Proof Extraction, and Pure Init-Only Lean 4 Certificate Emission},
  year      = {2026},
  month     = dec,
  version   = {1.5.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25168014},
  url       = {https://doi.org/10.5281/zenodo.25168014}
}
```

</details>

## Licensing & Attribution

- **Code, Dual CLIs, Lean 4 & Z3:** **MIT** ([LICENSE](LICENSE), [LICENSE-MIT](LICENSE-MIT)). **Manuscript (`paper/`):** **CC-BY-4.0** ([LICENSE-PAPER-CCBY4](LICENSE-PAPER-CCBY4)).
- **Author:** Jordan D. Endres — Independent Researcher ([jordanendres.com](https://jordanendres.com) · [ORCID `0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [jdendres93@gmail.com](mailto:jdendres93@gmail.com)). AI assistance: `Gemini 4 Neon xHigh` (all proofs & benchmarks machine-verified and human-reviewed).

*Affiliation Disclaimer:* This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
