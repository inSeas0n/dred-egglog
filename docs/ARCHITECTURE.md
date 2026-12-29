# DRed-CC v2 (`dred-egglog`) Architecture & Go API

Companion architectural reference to [`../README.md`](../README.md). Formal proof matrix and full microbenchmark tables live in [`BENCHMARKS_AND_PROOFS.md`](BENCHMARKS_AND_PROOFS.md).

## Architectural Highlights

- **Zero External Go Dependencies:** Pure Go standard library (`go.mod` has zero `require` entries).
- **Zero-Ghost Decremental Proof Extraction (`ExplainDAG`):** Every edge in the Rank-MSF stores full provenance (`EdgeID`, `Kind`, `RuleName`, `AxiomID`, `Epoch`, endpoints, operator, congruence children). After arbitrary out-of-order retractions (`Retract` / `DeleteFile` / `ApplyFileEdits`), `ExplainDAG(a, b)` extracts a minimal, cycle-free, topologically sorted witness DAG using strictly surviving edges (with recursive rank-bounded congruence and rule-premise expansion), returning `ErrInactiveTerm` for inactive/unknown terms and `ErrDisconnected` when disconnected.
- **Incremental Proof-Carrying E-Graph Extraction (`Extractor` / `ExplainExtraction`):** Attachable zero-overhead `Extractor` instances (`NewExtractor(e, cfg)`) maintain exact minimum tree costs incrementally under arbitrary edits and retractions using two-phase **DRed-Extract** (exact reverse support-cone invalidation + monotone Knuth-Dijkstra re-derivation with strict-superiority enforcement and `InfCost` op-forbidding). `ExplainExtraction(orig)` synthesizes hash-consed optimal expressions (`ExtractedDAG`) and strictly read-only, zero-ghost `ProofDAG`s (`orig = extracted`, using virtual `synth_*` IDs for un-interned composite subterms) that compile directly via `EmitLeanProof` without mutating `Engine`.
- **Pure `Init`-Only Lean 4.37.0 Proof Emission (`EmitLeanProof`, `PureInit437`):** Compiles any extracted `ProofDAG` (equality or synthesized extraction proof) into a standalone term-mode Lean 4.37.0 certificate (zero Mathlib, zero tactics, zero `sorry`, `#print axioms` clean: `does not depend on any axioms`) over explicit surviving axiom hypotheses via `Eq.refl`, `Eq.symm`, `Eq.trans`, `congrArg`, and `congr`.
- **Bounded Proof Bridge (`cmd/dred-proof-cli`) & Stratified Truth Maintenance (`cmd/dred-tms`):** Two zero-dependency Go CLIs built on the root engine — `cmd/dred-proof-cli` exposes bounded JSON stdin/stdout extraction and `PureInit437` emission, while `cmd/dred-tms` (`eval | verify-diff | version`) evaluates 2-pass stratified negation (`active(x) := supported(x) && !defeated(x)`) over converged Stratum-0 DRed-CC fixpoints with verified `RebuildFromBase` parity.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `types.go` | Core IDs, `Rule`, `FileSnapshot`, `EdgeProvenance`, `ProofStep`, `ProofDAG` |
| `connectivity.go` | Adaptive Two-Tier Rank-MSF connectivity manager (Tier-S stamped BFS + Tier-L promotion/demotion) with per-edge provenance |
| `tierl_lct.go` | Tier-L Sleator–Tarjan Link-Cut Tree (`lctNode`, `lctPathEdges`) and Treap Euler-Tour Tree (`ettNode`, `ComponentHeader`) |
| `buckets.go` | Doubly-linked canonical signature buckets for $`O(1)`$ congruence lookup and removal |
| `engine.go` | Rank-stratified WF-DRed-CC saturation, `Explain`, `Retract`, `DeleteFile`, `IsEdgeAlive`, `SurvivingBaseAxioms` |
| `proof.go` | `ExplainDAG`, rank-bounded congruence/rule expansion, `VerifyStructure`, `ValidateProofDAG` |
| `extract.go` | Attachable incremental DRed-Extract (`Extractor`), `AstSizeCost`/`AstDepthCost`/`WeightedOpCost`, `ExtractedDAG`, read-only `ExplainExtraction`, `ValidateExtractionProof` |
| `lean_emit.go`, `lean_emit_test.go` | Pure `Init`-only Lean 4.36/4.37 emitter (`EmitLeanProof`, `PureInit437`, supporting real `t_*` and read-only `synth_*` terms), `FindLeanBinary`, `VerifyLeanProofStrict` |
| `cmd/dred-proof-cli/` | Pure-Go (`CGO_ENABLED=0`) bounded JSON stdin/stdout bridge for `DRed-Extract` / `ExplainDAG` + `PureInit437` Lean 4.37.0 emission |
| `cmd/dred-tms/` | Zero-dependency 2-pass stratified Truth-Maintenance System CLI (`eval | verify-diff | version`) backed by `DRed-CC` |
| `golden_vectors_test.go`, `eclear_extract_test.go`, `slotted_dred_test.go`, `artifacts/*golden_vectors.json` | 148 Lean-emitted differential golden vectors (20 DRed + 64 Eclear + 64 balanced Slotted) verified bit-exact (`r=1.0`) across `DRed-CC`, `DRed-Extract`, `Eclear`, `SlottedDRed`, `dred-proof-cli`, and `dred-tms` |
| `eclear_extract.go`, `slotted_dred.go`, `mutants/slotted/`, `scripts/verify_slotted_mutants.py` | Eclear B-hypergraph removable-cycle pruner (`arXiv:2612.04180`) + v1.4.0 Decremental Slotted α-Symmetry E-Graph engine (`arXiv:2609.03998`) and 4/4 isolated `TemporaryDirectory()` BugInjection mutant verifier |
| `proof_explain_test.go`, `extract_test.go` | Diamond retractions, Lean mutation negative controls, CE-1a/1b/CE-6 ghost-cost cycle immunity, Tier-L swaps/peels, differential Knuth oracle, 10k-step metamorphic & native fuzzers, proof/extraction benchmarks |
| `adversarial_test.go`, `egglog_regression_test.go`, `fuzz_test.go`, `oracle_test.go`, `bench_test.go`, `go127_vnext_test.go` | Adversarial CE regressions, quotient-isomorphism differential oracle, 10k-step metamorphic fuzzer, `noscan` structural assertions, AVX-512 parity & benchmarks |
| `lean/` (`DecrementalEgglog.lean`, `OptimisticRollback.lean`, `Spec/{EclearSpec,SlottedDRedSpec}.lean`, `EclearProofs.lean`, `SlottedDRed.lean`, `Challenge.lean`, `VerifyAxioms.lean`, `Emit*.lean`, `neg/`) | Pure `Init`-only Lean 4.37.0 Lake/Palomar `5/5` + K6/K7 project (`permitted_axioms = []`): 49 zero-axiom flagship theorems (19 DRed + 3 OptimisticRollback + 19 Eclear + 8/28 SlottedDRed; 161 audited declarations), `#guard_msgs` pinning, 148 golden vectors, and 14 genuine kernel-failing negative controls |
| `formal/DecrementalEgglog.lean`, `formal/neg_*.lean` | Byte-synced standalone T1–T7 Lean 4.37.0 mirror + 4 legacy failing negative controls |
| `formal/z3_proof_dred_cc.py` | Z3 verification suite (7 `UNSAT` theorems incl. T5 Skolem, T6 Extract, T7 TMS + 8 `SAT` counterexamples incl. CE-7a/CE-7b) |
| `formalization.yaml`, `comparator.json` | Palomar `v0.4` formalization manifest & `5/5` `KERNEL_PARANOID` comparator receipt (`permitted_axioms = []`) |
| `paper/main.tex` | Technical manuscript source separating Lean 4, Z3, and empirical Go measurements (`CC-BY-4.0`, frozen in `v1.2.0`) |
| `.github/workflows/ci.yml` | Ubuntu CI verifying LF/SHA-256 integrity, Lean 4.37.0 Lake/Palomar + 8 negs + golden vectors, `go vet` / `go test -race`, and Z3 T1–T7 |
| `CITATION.cff`, `.zenodo.json`, `codemeta.json`, `SHA256SUMS.txt` | Archival citation metadata and LF-normalized SHA-256 manifest of all tracked repository files |

## Go API Quickstart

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

// Attach an incremental cost extractor (lazy delta Sync, zero overhead when detached).
ext := egglog.NewExtractor(e, egglog.ExtractorConfig{Cost: egglog.AstSizeCost})
defer ext.Close()

// Extract optimal tree + read-only zero-ghost Lean 4 equivalence proof (`fa = extracted`).
edag, extProof, err := ext.ExplainExtraction(fa)
if err != nil {
    panic(err)
}
_, _ = edag.Format(nil), extProof
```
