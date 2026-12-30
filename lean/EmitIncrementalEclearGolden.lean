/-
  EmitIncrementalEclearGolden.lean — Differential Refinement Golden Vector Emitter for
  v1.5.0 Dynamic Incremental & Decremental Eclear (`arXiv:2612.04180`, Lean 4.37.0 Pure-Init).
  Run strictly from the `lean/` directory via:
    lake env lean -D warningAsError=true -D warn.sorry=true --run EmitIncrementalEclearGolden.lean

  Thin IO wrapper invoking the literally zero-axiom pure executable oracle
  `VerifyAxioms.IncrementalEclearGoldenVectors.buildIncrementalEclearPayload`
  (audited in `VerifyAxioms.lean`) to emit deterministic LF JSON
  (`../artifacts/incremental_eclear_golden_vectors.json`) containing 64 canonical
  dynamic incremental/decremental B-hypergraph transition vectors.
-/
import VerifyAxioms.IncrementalEclearGoldenVectors

def main : IO Unit := do
  let outDir : System.FilePath := ".." / "artifacts"
  IO.FS.createDirAll outDir
  let outPath : System.FilePath := outDir / "incremental_eclear_golden_vectors.json"
  IO.FS.writeFile outPath VerifyAxioms.IncrementalEclearGoldenVectors.buildIncrementalEclearPayload
  IO.println s!"Wrote {VerifyAxioms.IncrementalEclearGoldenVectors.canonicalDynamicCases.length} incremental Eclear golden vectors to {outPath}"
