#!/usr/bin/env python3
"""Diffo C3/A end-to-end Lean-to-Go golden-vector parity & mutation negative-control test."""

from __future__ import annotations

import copy
import json
import os
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def _evaluate_golden_invariants(doc: dict) -> list[str]:
    """Check structural & semantic consistency of Lean-emitted golden vectors."""
    mismatches: list[str] = []
    cc_cases = doc.get("dred_cc_cases", [])
    ext_cases = doc.get("dred_extract_cases", [])
    cli_cases = doc.get("proof_cli_cases", [])
    tms_cases = doc.get("dred_tms_cases", [])
    total = len(cc_cases) + len(ext_cases) + len(cli_cases) + len(tms_cases)
    if total != int(doc.get("total_vectors", -1)):
        mismatches.append(f"total_vectors mismatch: {total} != {doc.get('total_vectors')}")
    for case in tms_cases:
        if len(case["open_conjectures"]) != int(case["open_count"]):
            mismatches.append(f"tms open_count drift in {case['name']}")
        if len(case["settled_conjectures"]) != int(case["settled_count"]):
            mismatches.append(f"tms settled_count drift in {case['name']}")
    for case in cli_cases:
        if case["expected_ok"] and int(case["expected_cost"]) == 0 and case["mode"] == "extract":
            mismatches.append(f"proof_cli zero extract cost drift in {case['name']}")
    return mismatches


def test_diffo_lean_model_vs_go_reference_golden_vectors() -> None:
    """Verify Lean 4.37.0 golden_vectors.json accept + reject cases against live Go reference."""
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    assert golden_path.is_file(), "Missing Lean-emitted artifacts/golden_vectors.json"
    lean_doc = json.loads(golden_path.read_text(encoding="utf-8"))

    # Confirm both positive (accept) and negative (reject/retracted) cases exist in the Lean model.
    accept_cc = [c for c in lean_doc["dred_cc_cases"] if c["connected_after"]]
    reject_cc = [c for c in lean_doc["dred_cc_cases"] if not c["connected_after"]]
    accept_ext = [c for c in lean_doc["dred_extract_cases"] if c["extractable_after"]]
    reject_ext = [c for c in lean_doc["dred_extract_cases"] if not c["extractable_after"]]
    accept_cli = [c for c in lean_doc["proof_cli_cases"] if c["expected_ok"]]
    assert len(accept_cc) >= 1 and len(reject_cc) >= 1
    assert len(accept_ext) >= 1 and len(reject_ext) >= 1
    assert len(accept_cli) >= 1
    assert _evaluate_golden_invariants(lean_doc) == []

    # Execute the live Go reference engine (`golden_vectors_test.go`) against Lean golden vectors.
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    proc = subprocess.run(
        ["go", "test", "-count=1", "-v", "-run", "TestGoldenVectors", "."],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )
    go_out = f"{proc.stdout}\n{proc.stderr}"
    assert proc.returncode == 0, f"Go reference TestGoldenVectors failed:\n{go_out}"
    assert "PASS" in go_out


def test_diffo_planted_mutation_negative_control_must_fail(tmp_path: Path) -> None:
    """Mutation negative control: tampering a Lean golden vector MUST be detected as drift."""
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    original = json.loads(golden_path.read_text(encoding="utf-8"))

    mutant = copy.deepcopy(original)
    assert len(mutant["dred_tms_cases"]) >= 1
    mutant["dred_tms_cases"][0]["open_count"] = int(mutant["dred_tms_cases"][0]["open_count"]) + 99
    mutant["total_vectors"] = int(mutant["total_vectors"]) + 1

    mutant_path = tmp_path / "tampered_golden_vectors.json"
    mutant_path.write_text(json.dumps(mutant, indent=2) + "\n", encoding="utf-8", newline="\n")
    tampered_loaded = json.loads(mutant_path.read_text(encoding="utf-8"))

    mismatches = _evaluate_golden_invariants(tampered_loaded)
    drift_detected = len(mismatches) >= 2
    assert drift_detected is True, "Planted golden-vector mutant must_fail invariant check"
