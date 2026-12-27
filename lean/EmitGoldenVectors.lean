/-
  DecrementalEgglog — Differential Refinement Golden Vector Emitter (Lean 4.37.0 Pure-Init).
  Run strictly from the `lean/` directory via:
    lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean

  Thin IO wrapper invoking the literally zero-axiom pure executable oracle
  `VerifyAxioms.GoldenVectors.buildPayload` (audited in `VerifyAxioms.lean`) to emit
  deterministic LF JSON (`../artifacts/golden_vectors.json`) containing 20 canonical
  executable witnesses spanning all 4 subsystems:
    - 5 DRed-CC connectivity, MSF re-linking, CE-1b & ExplainDAG witnesses
    - 5 DRed-Extract monotone strictly-superior cost & synth_* witnesses
    - 4 dred-proof-cli PureInit437 bounded-bridge witnesses
    - 6 dred-tms T7a–T7d 2-pass stratified negation witnesses (via `evalStratum1`)
-/
import VerifyAxioms.GoldenVectors

def main : IO Unit := do
  let outDir : System.FilePath := ".." / "artifacts"
  IO.FS.createDirAll outDir
  let outPath : System.FilePath := outDir / "golden_vectors.json"
  IO.FS.writeFile outPath VerifyAxioms.GoldenVectors.buildPayload
  IO.println s!"Wrote 20 golden vectors to {outPath}"
