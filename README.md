<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="DRed-CC v2: Proof-Carrying Decremental Egglog — 5,250.7x Faster 1,500-File Leaf Edit, 11 Zero-Axiom Init-Only Lean 4.36.0 Theorems, 5 UNSAT + 5 SAT Z3 Controls, Zero External Go Dependencies" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/dred-egglog/releases/tag/v1.1.0"><img src="https://img.shields.io/github/v/release/inSeas0n/dred-egglog?style=flat-square&color=3085ff&label=Release" alt="Release v1.1.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25316871"><img src="https://img.shields.io/badge/v1.1.0_DOI-10.5281%2Fzenodo.25316871-3085ff?style=flat-square" alt="v1.1.0 DOI"></a>
  <a href="https://github.com/inSeas0n/dred-egglog/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/dred-egglog/ci.yml?branch=main&style=flat-square&label=CI" alt="CI"></a>
  <a href="LICENSE-MIT"><img src="https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-30b89b?style=flat-square" alt="Licenses: MIT and CC-BY-4.0"></a>
  <a href="https://jordanendres.com/systems#dred-egglog"><img src="https://img.shields.io/badge/Hub-jordanendres.com-7472fe?style=flat-square" alt="Systems Hub"></a>
  <a href="https://jordanendres.com/papers/dred-egglog.pdf"><img src="https://img.shields.io/badge/Preprint-7pp_PDF-0f9d58?style=flat-square" alt="7-Page Preprint PDF"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal & Tools](https://jordanendres.com/systems#math-abstract) · Related: [`MathAbstract`](https://github.com/inSeas0n/MathAbstract) · [`Engram`](https://github.com/inSeas0n/Engram) · [`SphereLUT`](https://github.com/inSeas0n/SphereLUT) · [Agent Index](llms.txt) · [All 16 Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# DRed-CC v2: `dred-egglog` (`v1.1.0`)

`dred-egglog` is a zero-dependency Go implementation of **Proof-Carrying Decremental Egglog (DRed-CC v2)** combining adaptive two-tier Minimum-Rank Spanning Forest connectivity (Tier-S array forest + Tier-L Link-Cut and Euler-Tour Trees) with rank-stratified Delete-and-Rederive over congruence closure. After arbitrary out-of-order retractions, it extracts minimal zero-ghost witness DAGs (`ExplainDAG`) and compiles them into standalone, zero-axiom pure `Init`-only Lean 4.36.0 certificates (`EmitLeanProof`).

### Key Verified Results (`v1.0.0`, Ryzen 7 9800X3D, Go 1.27.4)

| Benchmark / Formal Gate | Baseline | **DRed-CC v2 (`dred-egglog`)** | Speedup / Verdict |
| :--- | :--- | :--- | :--- |
| **1-File Leaf Edit (1,500 files)** | Full Rebuild: `19,112.7 us` (`6.60 MB`) | **`3.64 us` (`1,735 B`, `12` allocs)** | **`5,250.7×` faster** |
| **Body-Only No-Op (300 files)** | Full Rebuild: `3,078.6 us` (`525 KB`) | **`0.86 us` (`312 B`, `6` allocs)** | **`3,597×` faster** |
| **Giant Class Leaf Peel (`\|C\| = 1,000`)** | Full Rebuild: `3,683.0 us` · Tier-S: `10.03 us` | **Tier-L LCT+ETT: `2.02 us` (`887 B`)** | **`1,827.8×` faster** |
| **Post-Retract Proof + Lean 4 Emission** | — | **`ExplainDAG`: `1.28 us` · `+Emit`: `9.39 us`** | **Zero-ghost surviving edges only** |
| **Lean 4 (`Init`-Only) Theorems T1–T4, T6** | — | **15 theorems + 4 failing neg controls** | **`0` axioms (`#print axioms` clean on 4.36 & 4.37)** |
| **Z3 5.4.1 Formal + Counterexample Suite** | — | **6 `UNSAT` (incl. T5 Skolem, T6 Extract) + 6 `SAT` CEs** | **12/12 verified (`exit 0`)** |

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/dred-arch-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/dred-arch-light.svg">
    <img alt="DRed-CC v2 Decremental Egglog Architecture and Measured Go 1.27.4 Speedups up to 5,250.7x" src="assets/dred-arch-light.svg" width="100%">
  </picture>
</p>

## v1.1.0 Engine Performance (Wave G5-FrontierVNext)

`v1.1.0` adds `noscan` arena/intrusive-DLL pools (`29` structural assertions), WCOJ bitset e-matching, tag-guard short-circuiting, and opt-in `GOEXPERIMENT=simd` AVX-512 kernels (10-round ABBA vs. `v1.0.0`, Ryzen 7 9800X3D, `0` external Go deps, 100% Lean/Z3 parity):

| Benchmark | `v1.0.0` (`v1`) | `v1.1.0` (`v1`) | `v1.1.0` (`v4+simd`) | Allocs (`v1.0.0 -> v1.1.0`) |
| :--- | :---: | :---: | :---: | :---: |
| `CyclicTriangleWCOJ` | `76.57 ms` | **`5.16 ms` (`14.84x`)** | **`5.22 ms` (`14.68x`, `p=1.83e-4`)** | `2,065 -> 42` |
| `TermArgDiamondJoin` | `270.0 us` | **`80.43 us` (`3.36x`)** | **`80.42 us` (`3.36x`, `p=1.83e-4`)** | `490 -> 90` (`133.0 KB -> 65.9 KB`) |
| `TierLLCTPeel1000` | `5.26 us` | `4.80 us` (`1.10x`, `p=3.61e-3`) | **`4.63 us` (`1.14x`, `p=1.01e-3`)** | `22 -> 15` (`1,920 B -> 784 B`) |

```bash
# Opt-in AVX-512 build/test (Go 1.27+, strictly CGO_ENABLED=0)
CGO_ENABLED=0 GOAMD64=v4 GOEXPERIMENT=simd go test -count=1 ./...
```

## Incremental Proof-Carrying Extraction (`DRed-Extract`)

Attachable zero-overhead `Extractor` instances (`NewExtractor(e, cfg)`) maintain exact minimum monotone tree costs incrementally across arbitrary out-of-order retractions using two-phase **DRed-Extract** (exact reverse support-cone over-invalidation + monotone Knuth-Dijkstra re-derivation, `noscan` flat arenas, `AstSizeCost` / `AstDepthCost` / `WeightedOpCost` with `InfCost` op-forbidding, and fail-closed `ErrNonSuperiorCost` strict-superiority enforcement). `ExplainExtraction(orig)` synthesizes hash-consed optimal expressions (`ExtractedDAG`) and strictly read-only, zero-ghost `ProofDAG`s (`orig = extracted`, using virtual `synth_*` IDs for un-interned composite subterms) that compile directly to pure `Init`-only zero-axiom Lean 4 certificates via `EmitLeanProof` (proved in Lean 4 Theorems **T6a–T6d** + failing negative control `neg_ghost_cost_cycle.lean` + Z3 **T6/CE-6**):

| Extraction Benchmark (Ryzen 7 9800X3D, Go 1.27.4, `CGO_ENABLED=0`) | Full Knuth Rebuild | **Incremental `DRed-Extract`** | Speedup / Notes |
| :--- | ---: | ---: | :--- |
| **1-File Leaf Edit + Extract (1,500 files)** | `280.11 us` (`68.4 KB`, `2,107` allocs) | **`4.89 us` (`1,309 B`, `10` allocs)** | **`57.3×` faster** (`52.3×` less alloc) |
| **Giant Tier-L Peel + Extract (`\|C\| = 1,000`)** | `50.79 us` | **`1.68 us` (`1,204 B`, `9` allocs)** | **`30.2×` faster** (`O(1)` non-best peel) |
| **Synthesized Post-Retract Proof + Lean 4 Emit** | — | **`ExplainExtraction`: `1.37 us` · `+Emit`: `9.04 us`** | **Read-only `synth_*`, `0` axioms** |

## 60-Second Quickstart & Verification

```powershell
# 1. Go static analysis, full unit/oracle/fuzz suite & race detector
go vet ./...
go test -race -p 2 -parallel 2 -count=1 ./...

# 2. Pure Init-only Lean 4 theorems (expect exit 0, 0 axioms) & 4 failing negative controls (exit 1)
lean -D warningAsError=true -D warn.sorry=true formal/DecrementalEgglog.lean
lean -D warningAsError=true -D warn.sorry=true formal/neg_retracted_edge.lean; lean -D warningAsError=true -D warn.sorry=true formal/neg_non_msf_cycle.lean; lean -D warningAsError=true -D warn.sorry=true formal/neg_ghost_cycle_rank.lean; lean -D warningAsError=true -D warn.sorry=true formal/neg_ghost_cost_cycle.lean

# 3. Z3 formal proof + counterexample suite & SHA-256 manifest audit
$env:PYTHONUTF8 = '1'; python formal/z3_proof_dred_cc.py
sha256sum -c SHA256SUMS.txt
```

## Deep-Dive Documentation

- **Architecture & Go API Example:** [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — `ExplainDAG`, `EmitLeanProof`, full 15-file repository layout, and end-to-end Go quickstart snippet.
- **Formal Proofs & Microbenchmarks:** [`docs/BENCHMARKS_AND_PROOFS.md`](docs/BENCHMARKS_AND_PROOFS.md) — Complete T1–T5 scope matrix, full 15-row Go 1.27.4 microbenchmark table, and reproduction commands.
- **Technical Preprint & Agent Index:** [`paper/main.tex`](paper/main.tex) · [7-Page Preprint PDF](https://jordanendres.com/papers/dred-egglog.pdf) · [`llms.txt`](llms.txt) · [`AGENTS.md`](AGENTS.md) · [`SHA256SUMS.txt`](SHA256SUMS.txt) · Concept DOI [`10.5281/zenodo.25168014`](https://doi.org/10.5281/zenodo.25168014).

<details>
<summary>BibTeX Citation (dred-egglog v1.1.0)</summary>

```bibtex
@software{endres2026dredegglog,
  author       = {Jordan D. Endres},
  title        = {Proof-Carrying Decremental Egglog (DRed-CC v2): Well-Founded Rank-MSF Connectivity, Zero-Ghost Proof Extraction, and Pure Init-Only Lean 4 Certificate Emission},
  year         = {2026},
  month        = dec,
  version      = {1.1.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25316871},
  url          = {https://doi.org/10.5281/zenodo.25316871}
}
```

</details>

## Licensing & Attribution

- **Go Library, Tests, Lean 4 & Z3 Suites:** **MIT** ([LICENSE](LICENSE), [LICENSE-MIT](LICENSE-MIT)). **Technical Manuscript** (`paper/`): **CC-BY-4.0** ([LICENSE-PAPER-CCBY4](LICENSE-PAPER-CCBY4)).
- **Author:** Jordan D. Endres — Independent Researcher ([jordanendres.com](https://jordanendres.com) · [ORCID `0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [jdendres93@gmail.com](mailto:jdendres93@gmail.com)).

*AI Assistance Disclosure:* Research tooling, formalization scripts, and manuscript drafts are developed with AI assistance (Gemini 4 Neon xHigh); all mathematical statements, Lean 4 / Z3 proofs, and empirical benchmarks are independently machine-verified and human-reviewed.

*Affiliation Disclaimer:* This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.
