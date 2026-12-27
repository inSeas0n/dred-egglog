/-
  EmitEclearGolden.lean — Differential Refinement Golden Vector Emitter for Eclear
  B-Hypergraph Removable-Cycle Pruning (`arXiv:2612.04180`, Lean 4.37.0 Pure-Init).
  Run strictly from the `lean/` directory via:
    lake env lean -D warningAsError=true -D warn.sorry=true --run EmitEclearGolden.lean

  Thin IO wrapper invoking the literally zero-axiom pure executable oracle
  `VerifyAxioms.EclearGoldenVectors.buildEclearPayload` (audited in `VerifyAxioms.lean`)
  to emit deterministic LF JSON (`../artifacts/eclear_golden_vectors.json`) containing
  64 canonical B-hypergraph removable-cycle pruning cases.
-/
import VerifyAxioms.EclearGoldenVectors

def main : IO Unit := do
  let outDir : System.FilePath := ".." / "artifacts"
  IO.FS.createDirAll outDir
  let outPath : System.FilePath := outDir / "eclear_golden_vectors.json"
  IO.FS.writeFile outPath VerifyAxioms.EclearGoldenVectors.buildEclearPayload
  IO.println s!"Wrote {VerifyAxioms.EclearGoldenVectors.canonicalCases.length} Eclear golden vectors to {outPath}"
