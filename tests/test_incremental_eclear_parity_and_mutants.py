#!/usr/bin/env python3
"""End-to-end verification suite for dred-egglog v1.5.0 Online Incremental &
Decremental Eclear-Fused Extraction: Lean zero-axiom audit (14 flagship theorems),
neg_14..16 kernel refutations, 64/64 Lean<->Go dynamic golden parity, 4/4 isolated
TempDir BugInjection mutants, 0 external Go deps, 0 CR bytes, and 0 host path leaks."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"


def _base_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CGO_ENABLED"] = "0"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def test_incremental_eclear_lean_zero_axioms_and_negative_controls() -> None:
    """Confirm all 14 IncrementalEclearProofs flagship theorems and the golden oracle
    depend on literally [] zero axioms and neg_14..16 fail closed in Lean 4.37.0."""
    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", "VerifyAxioms.lean"],
        cwd=str(LEAN_DIR),
        env=_base_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )
    out = f"{proc.stdout}\n{proc.stderr}"
    assert proc.returncode == 0, f"VerifyAxioms.lean failed:\n{out}"
    inc_lines = [ln for ln in out.splitlines() if "IncrementalEclearProofs." in ln]
    assert len(inc_lines) == 14, f"Expected 14 IncrementalEclearProofs axiom lines, got {len(inc_lines)}"
    for ln in inc_lines:
        assert "does not depend on any axioms" in ln, f"Axiom leak detected: {ln}"

    oracle_lines = [ln for ln in out.splitlines() if "IncrementalEclearGoldenVectors." in ln]
    assert len(oracle_lines) == 3, f"Expected 3 golden oracle lines, got {len(oracle_lines)}"
    for ln in oracle_lines:
        assert "does not depend on any axioms" in ln, f"Oracle axiom leak detected: {ln}"

    for neg_name in (
        "neg_14_stale_self_loop_after_split.lean",
        "neg_15_missed_revival_after_insert.lean",
        "neg_16_stale_domination_after_delete.lean",
    ):
        neg_path = LEAN_DIR / "neg" / neg_name
        assert neg_path.is_file(), f"Missing negative control {neg_name}"
        neg_proc = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", str(neg_path)],
            cwd=str(LEAN_DIR),
            env=_base_env(),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
            check=False,
        )
        neg_out = f"{neg_proc.stdout}\n{neg_proc.stderr}"
        assert neg_proc.returncode != 0, f"Negative control {neg_name} unexpectedly passed!\n{neg_out}"
        assert "proved that the proposition" in neg_out and "is false" in neg_out, (
            f"Negative control {neg_name} did not fail with kernel refutation:\n{neg_out}"
        )


def test_incremental_eclear_lean_vs_go_64_golden_vectors() -> None:
    """Verify 64/64 Lean-emitted dynamic Eclear golden vectors match Go bit-exact."""
    golden_path = REPO_ROOT / "artifacts" / "incremental_eclear_golden_vectors.json"
    assert golden_path.is_file(), "Missing artifacts/incremental_eclear_golden_vectors.json"
    raw = golden_path.read_bytes()
    assert b"\r" not in raw, "CR byte detected in incremental_eclear_golden_vectors.json"
    assert raw.endswith(b"\n") and not raw.endswith(b"\n\n"), "Must end with single LF"

    doc = json.loads(raw.decode("utf-8"))
    assert doc["schema"] == "dred-egglog-incremental-eclear-golden-vectors-v1"
    assert doc["source_paper"] == "arXiv:2612.04180"
    assert doc["lean_toolchain"] == "leanprover/lean4:v4.37.0"
    assert doc["axioms"] == []
    assert doc["total_vectors"] == 64
    cases = doc["dynamic_eclear_cases"]
    assert len(cases) == 64
    for c in cases:
        assert c["sandwich_exact"] is True

    proc = subprocess.run(
        ["go", "test", "-count=1", "-v", "-run", "^TestIncrementalEclearGoldenVectorsParity64$", "."],
        cwd=str(REPO_ROOT),
        env=_base_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )
    out = f"{proc.stdout}\n{proc.stderr}"
    assert proc.returncode == 0, f"Go 64-vector parity failed:\n{out}"
    assert "checked=64/64" in out
    assert "agreement_rate=1.000000" in out
    assert "Pearson r=1.000000" in out


def test_incremental_eclear_mutants_4_of_4_and_tampered_diffo() -> None:
    """Run read-only scripts/verify_incremental_eclear_mutants.py and assert 4/4 PASS_BUG_CAUGHT."""
    script = REPO_ROOT / "scripts" / "verify_incremental_eclear_mutants.py"
    assert script.is_file()
    proc = subprocess.run(
        [sys.executable, str(script)],
        cwd=str(REPO_ROOT),
        env=_base_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=180,
        check=False,
    )
    assert proc.returncode == 0, f"Mutant verifier failed:\n{proc.stdout}\n{proc.stderr}"
    report = json.loads(proc.stdout)
    assert report["ok"] is True
    assert report["baseline_ok"] is True
    assert report["mutants_total"] == 4
    assert report["mutants_caught"] == 4
    assert report["live_repo_unchanged"] is True
    assert report["diffo_tampered_json"]["verdict"] == "PASS_TAMPERED_REJECTED"
    for m in report["mutants"]:
        assert m["git_apply_ok"] is True
        assert m["compile_error"] is False
        assert m["witness_matched"] is True
        assert m["verdict"] == "PASS_BUG_CAUGHT"


def test_incremental_eclear_receipt_and_hygiene() -> None:
    """Verify sanitized mutant receipt, LF hygiene, and zero external Go dependencies."""
    receipt_path = REPO_ROOT / "artifacts" / "incremental_eclear_mutants_receipt.json"
    assert receipt_path.is_file(), "Missing artifacts/incremental_eclear_mutants_receipt.json"
    raw = receipt_path.read_bytes()
    assert b"\r" not in raw, "CR byte detected in incremental_eclear_mutants_receipt.json"
    text = raw.decode("utf-8")
    assert "C:\\Users\\" not in text and "/Users/" not in text, "Host path leak in receipt!"
    doc = json.loads(text)
    assert doc["ok"] is True and doc["mutants_caught"] == 4

    go_mod = (REPO_ROOT / "go.mod").read_text(encoding="utf-8")
    assert "require " not in go_mod, "External Go dependency detected in go.mod!"
