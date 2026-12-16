# DRed-CC v2 (`dred-egglog`) Architecture & Go API

Companion architectural reference to [`../README.md`](../README.md). Formal proof matrix and full microbenchmark tables live in [`BENCHMARKS_AND_PROOFS.md`](BENCHMARKS_AND_PROOFS.md).

## Architectural Highlights

- **Zero External Go Dependencies:** Pure Go standard library (`go.mod` has zero `require` entries).
- **Zero-Ghost Decremental Proof Extraction (`ExplainDAG`):** Every edge in the Rank-MSF stores full provenance (`EdgeID`, `Kind`, `RuleName`, `AxiomID`, `Epoch`, endpoints, operator, congruence children). After arbitrary out-of-order retractions (`Retract` / `DeleteFile` / `ApplyFileEdits`), `ExplainDAG(a, b)` extracts a minimal, cycle-free, topologically sorted witness DAG using strictly surviving edges (with recursive rank-bounded congruence and rule-premise expansion), returning `ErrInactiveTerm` for inactive/unknown terms and `ErrDisconnected` when disconnected.
- **Pure `Init`-Only Lean 4.36.0 Proof Emission (`EmitLeanProof`):** Compiles any extracted `ProofDAG` into a standalone term-mode Lean 4.36.0 certificate (zero Mathlib, zero tactics, zero `sorry`, `#print axioms` clean: `does not depend on any axioms`) over explicit surviving axiom hypotheses via `Eq.refl`, `Eq.symm`, `Eq.trans`, `congrArg`, and `congr`.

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
```
