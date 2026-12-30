#!/usr/bin/env python3
"""Isolated TemporaryDirectory() BugInjection mutant & Diffo tampered-JSON verifier
for dred-egglog v1.5.0 Online Incremental & Decremental Eclear-Fused Extraction.

Strictly read-only by default (zero writes to live repository); pass
`--write <path>` to serialize a sanitized, workstation-path-free JSON receipt.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
MUTANTS_DIR = REPO_ROOT / "mutants" / "incremental_eclear"

MUTANT_SPECS: tuple[tuple[str, str, str], ...] = (
    ("M01", "m01_skip_split_revival.diff", "WITNESS_INCECLEAR_M01"),
    ("M02", "m02_skip_leaf_check_tier3a.diff", "WITNESS_INCECLEAR_M02"),
    ("M03", "m03_extractor_stale_self_loop_after_split.diff", "WITNESS_INCECLEAR_M03"),
    ("M04", "m04_extractor_stale_domination_after_delete.diff", "WITNESS_INCECLEAR_M04"),
)


def _repo_tree_fingerprint(root: Path) -> str:
    """Deterministic SHA-256 fingerprint of all live Go, Lean, Python, diff, and JSON files."""
    h = hashlib.sha256()
    skip_dirs = {".git", ".lake", ".pytest_cache", "__pycache__"}
    files = sorted(
        p
        for p in root.rglob("*")
        if p.is_file()
        and not any(part in skip_dirs for part in p.relative_to(root).parts)
        and p.suffix in {".go", ".lean", ".py", ".json", ".toml", ".mod", ".diff"}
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


def _copy_go_package_to_temp(dst: Path) -> None:
    for p in REPO_ROOT.iterdir():
        if p.is_file() and p.suffix in {".go", ".mod"}:
            shutil.copy2(p, dst / p.name)
    art_dst = dst / "artifacts"
    art_dst.mkdir(parents=True, exist_ok=True)
    shutil.copy2(
        REPO_ROOT / "artifacts" / "incremental_eclear_golden_vectors.json",
        art_dst / "incremental_eclear_golden_vectors.json",
    )


def _run_go_inc_eclear_tests(
    cwd: Path, extra_env: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    env = _base_env()
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        [
            "go",
            "test",
            "-count=1",
            "-v",
            "-run",
            "^(TestIncrementalEclearGoldenVectorsParity64|TestIncrementalEclearMutantWitnessesDirect)$",
            ".",
        ],
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )


def run_audit() -> dict[str, Any]:
    pre_fp = _repo_tree_fingerprint(REPO_ROOT)

    # 1. Baseline positive control in isolated temp dir (must pass).
    with tempfile.TemporaryDirectory(prefix="dred_inceclear_base_") as td:
        base_dir = Path(td)
        _copy_go_package_to_temp(base_dir)
        base_proc = _run_go_inc_eclear_tests(base_dir)
        base_out = f"{base_proc.stdout}\n{base_proc.stderr}"
        baseline_ok = base_proc.returncode == 0 and "PASS" in base_out

    # 2. 4/4 Go BugInjection mutants applied via git apply strictly in TemporaryDirectory().
    mutant_results: list[dict[str, Any]] = []
    caught = 0
    for mid, diff_name, token in MUTANT_SPECS:
        diff_path = MUTANTS_DIR / diff_name
        if not diff_path.is_file():
            mutant_results.append(
                {
                    "id": mid,
                    "diff": f"mutants/incremental_eclear/{diff_name}",
                    "witness_token": token,
                    "git_apply_ok": False,
                    "compile_error": False,
                    "verdict": "FAIL_MISSING_DIFF",
                }
            )
            continue

        with tempfile.TemporaryDirectory(prefix=f"dred_inceclear_{mid.lower()}_") as td:
            tmp_dir = Path(td)
            _copy_go_package_to_temp(tmp_dir)
            chk = subprocess.run(
                ["git", "apply", "--check", str(diff_path)],
                cwd=str(tmp_dir),
                env=_base_env(),
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=30,
                check=False,
            )
            if chk.returncode != 0:
                mutant_results.append(
                    {
                        "id": mid,
                        "diff": f"mutants/incremental_eclear/{diff_name}",
                        "witness_token": token,
                        "git_apply_ok": False,
                        "compile_error": False,
                        "verdict": "FAIL_GIT_APPLY_CHECK",
                    }
                )
                continue

            app = subprocess.run(
                ["git", "apply", str(diff_path)],
                cwd=str(tmp_dir),
                env=_base_env(),
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=30,
                check=False,
            )
            if app.returncode != 0:
                mutant_results.append(
                    {
                        "id": mid,
                        "diff": f"mutants/incremental_eclear/{diff_name}",
                        "witness_token": token,
                        "git_apply_ok": False,
                        "compile_error": False,
                        "verdict": "FAIL_GIT_APPLY",
                    }
                )
                continue

            proc = _run_go_inc_eclear_tests(tmp_dir)
            out = f"{proc.stdout}\n{proc.stderr}"
            compile_err = "[build failed]" in out or "build failed" in out.lower()
            genuine_test_fail = proc.returncode != 0 and (not compile_err) and ("--- FAIL:" in out)
            token_found = token in out
            if genuine_test_fail and token_found:
                verdict = "PASS_BUG_CAUGHT"
                caught += 1
            elif compile_err:
                verdict = "FAIL_COMPILE_ERROR_MUTANT"
            else:
                verdict = f"FAIL_MUTANT_ESCAPED(rc={proc.returncode})"

            mutant_results.append(
                {
                    "id": mid,
                    "diff": f"mutants/incremental_eclear/{diff_name}",
                    "witness_token": token,
                    "git_apply_ok": True,
                    "compile_error": compile_err,
                    "witness_matched": token_found,
                    "go_exit_code": proc.returncode,
                    "verdict": verdict,
                }
            )

    # 3. Diffo tampered-JSON negative control in isolated temp dir.
    golden_path = REPO_ROOT / "artifacts" / "incremental_eclear_golden_vectors.json"
    tampered_verdict = "FAIL_TAMPERED_JSON_ESCAPED"
    tampered_token = False
    with tempfile.TemporaryDirectory(prefix="dred_inceclear_tamper_") as td:
        tmp_dir = Path(td)
        _copy_go_package_to_temp(tmp_dir)
        doc = json.loads(golden_path.read_text(encoding="utf-8"))
        tampered = copy.deepcopy(doc)
        tampered["dynamic_eclear_cases"][0]["expected_after_count"] = (
            int(tampered["dynamic_eclear_cases"][0]["expected_after_count"]) + 7
        )
        t_path = tmp_dir / "tampered_inc_eclear_golden.json"
        t_path.write_text(json.dumps(tampered, indent=2) + "\n", encoding="utf-8", newline="\n")
        proc = _run_go_inc_eclear_tests(tmp_dir, extra_env={"INC_ECLEAR_GOLDEN_PATH": str(t_path)})
        out = f"{proc.stdout}\n{proc.stderr}"
        tampered_token = "FAIL_PARITY_MISMATCH" in out
        if proc.returncode != 0 and tampered_token and "[build failed]" not in out:
            tampered_verdict = "PASS_TAMPERED_REJECTED"

    post_fp = _repo_tree_fingerprint(REPO_ROOT)
    live_repo_unchanged = pre_fp == post_fp
    ok = (
        baseline_ok
        and caught == len(MUTANT_SPECS)
        and tampered_verdict == "PASS_TAMPERED_REJECTED"
        and live_repo_unchanged
    )

    return {
        "schema": "dred-egglog-incremental-eclear-mutants-receipt-v1",
        "ok": ok,
        "baseline_ok": baseline_ok,
        "mutants_total": len(MUTANT_SPECS),
        "mutants_caught": caught,
        "diffo_tampered_json": {
            "verdict": tampered_verdict,
            "fail_parity_mismatch_token": tampered_token,
        },
        "live_repo_unchanged": live_repo_unchanged,
        "mutants": mutant_results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify 4/4 Incremental Eclear Go BugInjection mutants in TempDir."
    )
    parser.add_argument("--write", type=str, default="", help="Optional path to write sanitized JSON receipt.")
    args = parser.parse_args(argv)

    report = run_audit()
    payload = json.dumps(report, indent=2) + "\n"
    if args.write:
        out_path = Path(args.write)
        if not out_path.is_absolute():
            out_path = REPO_ROOT / out_path
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(payload, encoding="utf-8", newline="\n")
    sys.stdout.write(payload)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
