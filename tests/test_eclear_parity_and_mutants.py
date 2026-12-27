#!/usr/bin/env python3
"""Eclear (arXiv:2612.04180) Lean<->Go 64-vector parity, tampered JSON fail-closed,
and isolated TemporaryDirectory() Go BugInjection mutant audit (M1, M2, M3)."""

from __future__ import annotations

import copy
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def _repo_tree_fingerprint(root: Path) -> str:
    """Deterministic SHA-256 fingerprint of all live Go, Lean, Python, and artifact JSON files."""
    h = hashlib.sha256()
    skip_dirs = {".git", ".lake", ".pytest_cache", "__pycache__"}
    files = sorted(
        p
        for p in root.rglob("*")
        if p.is_file()
        and not any(part in skip_dirs for part in p.relative_to(root).parts)
        and p.suffix in {".go", ".lean", ".py", ".json", ".toml", ".mod"}
    )
    for p in files:
        h.update(p.relative_to(root).as_posix().encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes())
        h.update(b"\0")
    return h.hexdigest()


def _base_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CGO_ENABLED"] = "0"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def _copy_go_workspace_to_temp(dst: Path) -> None:
    """Copy minimal Go package + Eclear golden vectors strictly into an isolated TempDir."""
    for p in REPO_ROOT.iterdir():
        if p.is_file() and p.suffix in {".go", ".mod"}:
            shutil.copy2(p, dst / p.name)
    art_dst = dst / "artifacts"
    art_dst.mkdir(parents=True, exist_ok=True)
    shutil.copy2(
        REPO_ROOT / "artifacts" / "eclear_golden_vectors.json",
        art_dst / "eclear_golden_vectors.json",
    )


def _run_go_eclear_parity(cwd: Path, extra_env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    env = _base_env()
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        ["go", "test", "-count=1", "-v", "-run", "^TestEclearGoldenVectorsParity64$", "."],
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )


def test_eclear_lean_vs_go_64_golden_vectors() -> None:
    """Verify >=64 Lean-emitted Eclear golden vectors match live pure-Go engine bit-exact."""
    golden_path = REPO_ROOT / "artifacts" / "eclear_golden_vectors.json"
    assert golden_path.is_file(), "Missing Lean-emitted artifacts/eclear_golden_vectors.json"
    raw = golden_path.read_bytes()
    assert b"\r" not in raw, "CRLF detected in artifacts/eclear_golden_vectors.json"

    doc = json.loads(raw.decode("utf-8"))
    assert doc["schema"] == "dred-egglog-eclear-golden-vectors-v1"
    assert doc["source_paper"] == "arXiv:2612.04180"
    assert doc["lean_toolchain"] == "leanprover/lean4:v4.37.0"
    cases = doc["eclear_cases"]
    assert len(cases) >= 64
    assert len(cases) == int(doc["total_vectors"])

    # Confirm all 4 pruning classes + idempotence + productivity invariance appear in corpus.
    assert sum(int(c["pruned_self_loops"]) for c in cases) >= 8
    assert sum(int(c["pruned_non_productive"]) for c in cases) >= 10
    assert sum(int(c["pruned_unreachable"]) for c in cases) >= 8
    assert sum(int(c["pruned_root_context_cycles"]) for c in cases) >= 8
    for c in cases:
        assert c["idempotent"] is True
        assert c["root_productive_before"] == c["root_productive_after"]
        total_pruned = (
            int(c["pruned_self_loops"])
            + int(c["pruned_non_productive"])
            + int(c["pruned_unreachable"])
            + int(c["pruned_root_context_cycles"])
        )
        assert int(c["surviving_nodes"]) + total_pruned == int(c["input_nodes"])

    proc = _run_go_eclear_parity(REPO_ROOT)
    out = f"{proc.stdout}\n{proc.stderr}"
    assert proc.returncode == 0, f"Live Go Eclear parity failed:\n{out}"
    assert "PASS" in out
    assert "Pearson r=1.000000" in out


def test_eclear_tampered_golden_json_fails_closed(tmp_path: Path) -> None:
    """Negative control: tampered golden JSON MUST fail closed with FAIL_PARITY_MISMATCH."""
    golden_path = REPO_ROOT / "artifacts" / "eclear_golden_vectors.json"
    doc = json.loads(golden_path.read_text(encoding="utf-8"))
    tampered = copy.deepcopy(doc)
    tampered["eclear_cases"][0]["surviving_ids"] = [999999]
    tampered_path = tmp_path / "tampered_eclear_golden.json"
    tampered_path.write_text(json.dumps(tampered, indent=2) + "\n", encoding="utf-8", newline="\n")

    proc = _run_go_eclear_parity(REPO_ROOT, extra_env={"ECLEAR_GOLDEN_PATH": str(tampered_path)})
    out = f"{proc.stdout}\n{proc.stderr}"
    assert proc.returncode != 0, f"Tampered golden JSON unexpectedly passed:\n{out}"
    assert "FAIL_PARITY_MISMATCH" in out


def test_eclear_isolated_tempdir_go_bug_injection_mutants() -> None:
    """Run 3 adversarial Go BugInjection mutants strictly in TemporaryDirectory()
    without touching the live repository (verified by pre/post SHA-256 fingerprint)."""
    pre_fp = _repo_tree_fingerprint(REPO_ROOT)

    mutants = [
        (
            "M1_skip_self_loop_check",
            "func eclearHasSelfLoop(head int, children []int) bool {\n\tfor _, c := range children {",
            "func eclearHasSelfLoop(head int, children []int) bool {\n\treturn false\n\tfor _, c := range children {",
        ),
        (
            "M2_drop_productive_guard",
            "func eclearProductiveCheck(\n",
            "func eclearProductiveCheck(\n",
        ),
        (
            "M3_skip_root_context_filter",
            "func eclearRootContextCheck(\n",
            "func eclearRootContextCheck(\n",
        ),
    ]

    def _inject_mutant(src: str, name: str) -> str:
        if name == "M1_skip_self_loop_check":
            target = "if eclearHasSelfLoop(e.head, e.children) {"
            repl = "if false && eclearHasSelfLoop(e.head, e.children) {"
        elif name == "M2_drop_productive_guard":
            target = "if !eclearProductiveCheck(cur, e, headOff, headEdges, prodGlobal, ctx) {"
            repl = "if false && !eclearProductiveCheck(cur, e, headOff, headEdges, prodGlobal, ctx) {"
        elif name == "M3_skip_root_context_filter":
            target = "if !eclearRootContextCheck(rootIdx, cur, e, headOff, headEdges, ctx) {"
            repl = "if false && !eclearRootContextCheck(rootIdx, cur, e, headOff, headEdges, ctx) {"
        else:
            raise ValueError(f"unknown mutant {name}")
        assert target in src, f"Mutant anchor not found for {name}"
        return src.replace(target, repl, 1)

    verdicts: dict[str, str] = {}
    for name, _, _ in mutants:
        with tempfile.TemporaryDirectory(prefix=f"eclear_mutant_{name}_") as td:
            tmp_dir = Path(td)
            _copy_go_workspace_to_temp(tmp_dir)
            go_file = tmp_dir / "eclear_extract.go"
            original_src = go_file.read_text(encoding="utf-8")
            mutated_src = _inject_mutant(original_src, name)
            assert mutated_src != original_src
            go_file.write_text(mutated_src, encoding="utf-8", newline="\n")

            proc = _run_go_eclear_parity(tmp_dir)
            out = f"{proc.stdout}\n{proc.stderr}"
            if proc.returncode != 0 and "FAIL_PARITY_MISMATCH" in out:
                verdicts[name] = "PASS_BUG_CAUGHT"
            else:
                verdicts[name] = f"FAIL_SILENT_PASS_MIRAGE(rc={proc.returncode})"
            assert verdicts[name] == "PASS_BUG_CAUGHT", f"Mutant {name} escaped!\n{out}"

    post_fp = _repo_tree_fingerprint(REPO_ROOT)
    assert pre_fp == post_fp, "Live repository tree fingerprint mutated during TempDir mutant run!"
    assert len(verdicts) == 3 and all(v == "PASS_BUG_CAUGHT" for v in verdicts.values())
