/-
  EmitSlottedGolden.lean — Differential Refinement Golden Vector Emitter for
  Decremental Slotted α-Symmetry E-Graphs (`dred-egglog v1.4.0`, `arXiv:2609.03998`,
  Lean 4.37.0 Pure-Init).
  Run from `lean/` via:
    lake env lean -D warningAsError=true -D warn.sorry=true --run EmitSlottedGolden.lean
  or pass `--stdout` to print the deterministic LF JSON payload to standard output.

  Thin IO wrapper invoking the literally zero-axiom pure executable oracle
  `VerifyAxioms.SlottedGoldenVectors.buildSlottedPayload` (audited in `VerifyAxioms.lean`)
  to emit 64 balanced accept+reject golden vectors (32 accept + 32 reject).
-/
import VerifyAxioms.SlottedGoldenVectors

def main (args : List String) : IO Unit := do
  let payload := VerifyAxioms.SlottedGoldenVectors.buildSlottedPayload
  if args.any (fun a => a == "--stdout") then
    IO.print payload
  else
    let outDir : System.FilePath := ".." / "artifacts"
    IO.FS.createDirAll outDir
    let outPath : System.FilePath := outDir / "slotted_golden_vectors.json"
    IO.FS.writeFile outPath payload
    IO.println s!"Wrote {VerifyAxioms.SlottedGoldenVectors.canonicalVectors.length} Slotted DRed golden vectors to {outPath}"
