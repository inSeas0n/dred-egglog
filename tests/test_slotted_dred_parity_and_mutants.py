#!/usr/bin/env python3
"""End-to-end verification suite for dred-egglog v1.4.0 Decremental Slotted
alpha-Symmetry E-Graphs: Lean zero-axiom audit, neg_12/neg_13 kernel refutation,
64/64 Lean<->Go golden parity, 4/4 isolated TempDir BugInjection mutants,
benchmark receipt validation, 0 external Go deps, 0 CR bytes, and 0 host path leaks."""

from __future__ import annotations

import json
import os
import re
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


def test_slotted_lean_zero_axioms_and_negative_controls() -> None:
    """Confirm all SlottedDRed theorems depend on literally [] zero axioms and
    both negative controls (neg_12, neg_13) fail closed in Lean 4.37.0."""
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
    slotted_lines = [ln for ln in out.splitlines() if "SlottedDRed." in ln]
    assert len(slotted_lines) >= 24, f"Expected >=24 SlottedDRed axiom lines, got {len(slotted_lines)}"
    for ln in slotted_lines:
        assert "does not depend on any axioms" in ln, f"Axiom leak detected: {ln}"

    for neg_name in (
        "neg_12_stale_symmetry_after_delete.lean",
        "neg_13_slot_alpha_capture.lean",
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


def test_slotted_lean_vs_go_64_golden_vectors() -> None:
    """Verify 64/64 balanced (32 accept + 32 reject) Lean golden vectors match Go bit-exact."""
    golden_path = REPO_ROOT / "artifacts" / "slotted_golden_vectors.json"
    assert golden_path.is_file(), "Missing artifacts/slotted_golden_vectors.json"
    raw = golden_path.read_bytes()
    assert b"\r" not in raw, "CR byte detected in slotted_golden_vectors.json"
    assert raw.endswith(b"\n") and not raw.endswith(b"\n\n"), "Must end with single LF"

    doc = json.loads(raw.decode("utf-8"))
    assert doc["schema"] == "dred-egglog-slotted-golden-vectors-v1"
    assert doc["lean_toolchain"] == "leanprover/lean4:v4.37.0"
    assert doc["total_vectors"] == 64
    assert doc["accept_vectors"] == 32
    assert doc["reject_vectors"] == 32
    cases = doc["slotted_cases"]
    assert len(cases) == 64
    assert sum(1 for c in cases if c["expect_accept"]) == 32
    assert sum(1 for c in cases if not c["expect_accept"]) == 32
    for c in cases:
        assert c["expect_accept"] == c["eval_accept"]
        assert c["delete_matches_rebuild"] is True
        assert c["safe_no_capture"] is True
        assert c["rollback_exact"] is True

    proc = subprocess.run(
        ["go", "test", "-count=1", "-v", "-run", "^TestSlottedDRedGoldenVectorsParity64$", "."],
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
    assert "checked=64 (accept=32 reject=32)" in out
    assert "agreement_rate=1.000000" in out
    assert "Pearson r=1.000000" in out


def test_slotted_mutants_4_of_4_and_tampered_diffo() -> None:
    """Run read-only scripts/verify_slotted_mutants.py and assert 4/4 PASS_BUG_CAUGHT."""
    script = REPO_ROOT / "scripts" / "verify_slotted_mutants.py"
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
    assert proc.returncode == 0, f"verify_slotted_mutants.py failed:\n{proc.stdout}\n{proc.stderr}"
    report = json.loads(proc.stdout)
    assert report["ok"] is True
    assert report["baseline_ok"] is True
    assert report["mutants_total"] == 4
    assert report["mutants_caught"] == 4
    assert report["live_repo_unchanged"] is True
    assert report["diffo_tampered_json"]["verdict"] == "PASS_TAMPERED_REJECTED"
    for m in report["mutants"]:
        assert m["verdict"] == "PASS_BUG_CAUGHT"
        assert m["git_apply_ok"] is True
        assert m["compile_error"] is False
        assert m["witness_matched"] is True


def test_slotted_receipt_zero_deps_lf_and_no_host_leaks() -> None:
    """Verify benchmark receipt, 0 external Go deps, 0 CR bytes, and 0 host path leaks."""
    # 1. Zero external Go deps.
    go_mod = (REPO_ROOT / "go.mod").read_text(encoding="utf-8")
    assert "require" not in go_mod, f"External Go dependency detected in go.mod:\n{go_mod}"

    # 2. Benchmark & summary receipt present and sane.
    receipt_path = REPO_ROOT / "artifacts" / "slotted_dred_receipt.json"
    assert receipt_path.is_file(), "Missing artifacts/slotted_dred_receipt.json"
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert receipt["schema"] == "dred-egglog-slotted-dred-receipt-v1"
    assert receipt["version"] == "1.4.0"
    assert receipt["permitted_axioms"] == []
    assert int(receipt["slotted_theorems_count"]) >= 24
    assert int(receipt["golden_vectors_total"]) == 64
    assert int(receipt["mutants_caught"]) == 4
    assert float(receipt["benchmark"]["speedup_x"]) >= 10.0

    # 3. 0 CR bytes in all new v1.4.0 files & receipts.
    checked_files = [
        REPO_ROOT / "slotted_dred.go",
        REPO_ROOT / "slotted_dred_test.go",
        REPO_ROOT / "lean" / "Spec" / "SlottedDRedSpec.lean",
        REPO_ROOT / "lean" / "SlottedDRed.lean",
        REPO_ROOT / "lean" / "EmitSlottedGolden.lean",
        REPO_ROOT / "lean" / "VerifyAxioms" / "SlottedGoldenVectors.lean",
        REPO_ROOT / "lean" / "neg" / "neg_12_stale_symmetry_after_delete.lean",
        REPO_ROOT / "lean" / "neg" / "neg_13_slot_alpha_capture.lean",
        REPO_ROOT / "scripts" / "verify_slotted_mutants.py",
        REPO_ROOT / "tests" / "test_slotted_dred_parity_and_mutants.py",
        REPO_ROOT / "artifacts" / "slotted_golden_vectors.json",
        REPO_ROOT / "artifacts" / "slotted_mutants_receipt.json",
        REPO_ROOT / "artifacts" / "slotted_dred_receipt.json",
        REPO_ROOT / "docs" / "SLOTTED_DRED_v1_4.md",
        *sorted((REPO_ROOT / "mutants" / "slotted").glob("*.diff")),
    ]
    host_leak_re = re.compile(
        r"(?:[A-Za-z]:[\\/]+(?:Users|Antigravity)|/(?:Users|home)/[A-Za-z0-9._-]+/)",
        re.IGNORECASE,
    )
    for fpath in checked_files:
        assert fpath.is_file(), f"Expected v1.4.0 file missing: {fpath}"
        raw = fpath.read_bytes()
        assert b"\r" not in raw, f"CR byte detected in {fpath.relative_to(REPO_ROOT)}"
        txt = raw.decode("utf-8")
        if fpath != Path(__file__).resolve():
            assert not host_leak_re.search(txt), f"Workstation path leak in {fpath.relative_to(REPO_ROOT)}"
