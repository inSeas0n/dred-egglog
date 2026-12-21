# dred-egglog — Agent Build & Verification Invariants
<!-- governance: audience=agent authority=normative lifecycle=current mutation=human-approved -->

- **Primary Verification:** Run `go vet ./...`, `go test -race -p 2 -parallel 2 -count=1 ./...`, `CGO_ENABLED=0 GOAMD64=v4 GOEXPERIMENT=simd go test -count=1 ./...`, and `python formal/z3_proof_dred_cc.py` before committing changes.
- **Lean 4.37.0 Palomar Gate (`lean/`):** Run `cd lean && lake build && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean && lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean`; enforce literally zero axioms (`permitted_axioms = []`), keep `formal/DecrementalEgglog.lean` byte-synced, and confirm all 8 `lean/neg/neg_*.lean` controls exit non-zero.
- **Golden Vectors & Dual CLIs:** Keep `artifacts/golden_vectors.json` synced via `lake env lean --run EmitGoldenVectors.lean` and verified by `golden_vectors_test.go` (`cmd/dred-proof-cli`, `cmd/dred-tms`, `PureInit437`). Keep `go.mod` strictly zero external dependencies.
- **Archival Checksums & Line Endings:** Keep tracked text files LF-only (`\n`) and regenerate `SHA256SUMS.txt` via `agy-verify.exe publish-audit --write-sha256sums --repo dred-egglog --site-root ""`.
- **Zenodo Archival Safety:** Never edit `paper/main.tex` during code-only releases; never re-tag a published Zenodo release. See `llms.txt`, `formalization.yaml`, and `comparator.json` for Palomar 5/5 and DOI metadata.
