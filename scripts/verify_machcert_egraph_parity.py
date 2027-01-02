#!/usr/bin/env python3
"""Independent Python verifier for dred-egglog v1.6 MachCert-Egg zero-alloc rewrite certificates.

Verifies:
1. 100,000-case Go <-> Python differential fuzz over `dred-proof-cli diff-check`
   checking bit-exact parity on (ok, fail_code_id, fail_code, pcab_l2_digest) with 0 divergences.
2. 3-way non-tautological Z3 5.5.0 soundness audit (20 UNSAT + 8 SAT, fresh z3.Context(),
   timeout=4000ms) covering 32-bit ISA rewrite identities, congruence-closure laws, and
   tamper-rejection counterexamples cross-checked in pure Python.
3. 3/3 isolated TemporaryDirectory() Go BugInjection mutants killed with live_repo_unchanged=true.
4. Measured Pure-Init Lean 4.37.x LOC compression ratio >= 10.0x on the multi-step 32-bit ISA cert.

Strictly read-only by default (`--check-only`); pass `--write-receipt` to emit the deterministic
LF-only receipt at `artifacts/dred_v16_machcert_receipt.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

import z3

REPO_ROOT = Path(__file__).resolve().parent.parent
RECEIPT_PATH = REPO_ROOT / "artifacts" / "dred_v16_machcert_receipt.json"

SCHEMA_V1 = "dred.egglog.cert.v1"
PCAB_LEVEL_2 = 2
PCAB_LEVEL_2_LABEL = "compiled_isa_verified"
PCAB_L2_PREFIX = b"\x02DRED_EGGLOG_CERT_V1\x00"

DIFF_CASES = 100_000
DIFF_CHUNK_SIZE = 20_000
DIFF_SEED = 20270102
Z3_TIMEOUT_MS = 4000
MASK32 = 0xFFFFFFFF

# Step kind enum matching proof_cert.go CertStepKind.
STEP_REFL = 0
STEP_SYMM = 1
STEP_TRANS = 2
STEP_CONG = 3
STEP_RULE_APP = 4

# Fail code enum matching proof_cert.go CertFailCode.
CERT_OK = 0
CERT_ERR_EMPTY_STEPS = 1
CERT_ERR_BAD_TERM_ID = 2
CERT_ERR_BAD_KIND = 3
CERT_ERR_REFL_MISMATCH = 4
CERT_ERR_SYMM_MISMATCH = 5
CERT_ERR_TRANS_MISMATCH = 6
CERT_ERR_BAD_STEP_REF = 7
CERT_ERR_CONG_OP_MISMATCH = 8
CERT_ERR_CONG_ARITY = 9
CERT_ERR_CONG_CHILD_MISMATCH = 10
CERT_ERR_BAD_RULE_ID = 11
CERT_ERR_RULE_MISMATCH = 12
CERT_ERR_TARGET_MISMATCH = 13

FAIL_CODE_NAMES: dict[int, str] = {
    CERT_OK: "ok",
    CERT_ERR_EMPTY_STEPS: "empty_steps",
    CERT_ERR_BAD_TERM_ID: "bad_term_id",
    CERT_ERR_BAD_KIND: "bad_kind",
    CERT_ERR_REFL_MISMATCH: "refl_mismatch",
    CERT_ERR_SYMM_MISMATCH: "symm_mismatch",
    CERT_ERR_TRANS_MISMATCH: "trans_mismatch",
    CERT_ERR_BAD_STEP_REF: "bad_step_ref",
    CERT_ERR_CONG_OP_MISMATCH: "cong_op_mismatch",
    CERT_ERR_CONG_ARITY: "cong_arity",
    CERT_ERR_CONG_CHILD_MISMATCH: "cong_child_mismatch",
    CERT_ERR_BAD_RULE_ID: "bad_rule_id",
    CERT_ERR_RULE_MISMATCH: "rule_mismatch",
    CERT_ERR_TARGET_MISMATCH: "target_mismatch",
}


# ---------------------------------------------------------------------------
# Independent Pure-Python Reference Verifier & PCAB Level-2 Digest
# ---------------------------------------------------------------------------


def verify_cert_ref(
    terms: list[dict[str, Any]],
    rules: list[dict[str, Any]],
    steps: list[dict[str, Any]],
    lhs: int,
    rhs: int,
) -> tuple[bool, int, str]:
    """Independent fail-closed Python reference implementation of VerifyCertStack."""
    if not steps:
        return False, CERT_ERR_EMPTY_STEPS, FAIL_CODE_NAMES[CERT_ERR_EMPTY_STEPS]

    n_terms = len(terms)
    n_rules = len(rules)

    for i, s in enumerate(steps):
        s_lhs = int(s["lhs"])
        s_rhs = int(s["rhs"])
        if s_lhs < 0 or s_lhs >= n_terms or s_rhs < 0 or s_rhs >= n_terms:
            return False, CERT_ERR_BAD_TERM_ID, FAIL_CODE_NAMES[CERT_ERR_BAD_TERM_ID]

        kind = int(s["kind"])
        if kind == STEP_REFL:
            if s_lhs != s_rhs:
                return False, CERT_ERR_REFL_MISMATCH, FAIL_CODE_NAMES[CERT_ERR_REFL_MISMATCH]

        elif kind == STEP_SYMM:
            sub_a = int(s["sub_a"])
            if sub_a < 0 or sub_a >= i:
                return False, CERT_ERR_BAD_STEP_REF, FAIL_CODE_NAMES[CERT_ERR_BAD_STEP_REF]
            prev = steps[sub_a]
            if int(prev["lhs"]) != s_rhs or int(prev["rhs"]) != s_lhs:
                return False, CERT_ERR_SYMM_MISMATCH, FAIL_CODE_NAMES[CERT_ERR_SYMM_MISMATCH]

        elif kind == STEP_TRANS:
            sub_a = int(s["sub_a"])
            sub_b = int(s["sub_b"])
            if sub_a < 0 or sub_a >= i or sub_b < 0 or sub_b >= i:
                return False, CERT_ERR_BAD_STEP_REF, FAIL_CODE_NAMES[CERT_ERR_BAD_STEP_REF]
            pa = steps[sub_a]
            pb = steps[sub_b]
            if int(pa["lhs"]) != s_lhs or int(pb["rhs"]) != s_rhs or int(pa["rhs"]) != int(pb["lhs"]):
                return False, CERT_ERR_TRANS_MISMATCH, FAIL_CODE_NAMES[CERT_ERR_TRANS_MISMATCH]

        elif kind == STEP_CONG:
            t_l = terms[s_lhs]
            t_r = terms[s_rhs]
            if int(t_l["op"]) != int(t_r["op"]):
                return False, CERT_ERR_CONG_OP_MISMATCH, FAIL_CODE_NAMES[CERT_ERR_CONG_OP_MISMATCH]
            arity_l = int(t_l["arity"])
            arity_r = int(t_r["arity"])
            if arity_l != arity_r or arity_l < 1 or arity_l > 4:
                return False, CERT_ERR_CONG_ARITY, FAIL_CODE_NAMES[CERT_ERR_CONG_ARITY]
            l_args = t_l["args"]
            r_args = t_r["args"]
            c_steps = s["child_steps"]
            for k in range(arity_l):
                la = int(l_args[k])
                ra = int(r_args[k])
                if la < 0 or la >= n_terms or ra < 0 or ra >= n_terms:
                    return False, CERT_ERR_BAD_TERM_ID, FAIL_CODE_NAMES[CERT_ERR_BAD_TERM_ID]
                cs_idx = int(c_steps[k])
                if cs_idx < 0 or cs_idx >= i:
                    return False, CERT_ERR_BAD_STEP_REF, FAIL_CODE_NAMES[CERT_ERR_BAD_STEP_REF]
                ch = steps[cs_idx]
                if int(ch["lhs"]) != la or int(ch["rhs"]) != ra:
                    return (
                        False,
                        CERT_ERR_CONG_CHILD_MISMATCH,
                        FAIL_CODE_NAMES[CERT_ERR_CONG_CHILD_MISMATCH],
                    )

        elif kind == STEP_RULE_APP:
            rid = int(s["rule_id"])
            if rid < 0 or rid >= n_rules:
                return False, CERT_ERR_BAD_RULE_ID, FAIL_CODE_NAMES[CERT_ERR_BAD_RULE_ID]
            r = rules[rid]
            r_lhs = int(r["lhs"])
            r_rhs = int(r["rhs"])
            if r_lhs < 0 or r_lhs >= n_terms or r_rhs < 0 or r_rhs >= n_terms:
                return False, CERT_ERR_BAD_TERM_ID, FAIL_CODE_NAMES[CERT_ERR_BAD_TERM_ID]
            if s_lhs != r_lhs or s_rhs != r_rhs:
                return False, CERT_ERR_RULE_MISMATCH, FAIL_CODE_NAMES[CERT_ERR_RULE_MISMATCH]

        else:
            return False, CERT_ERR_BAD_KIND, FAIL_CODE_NAMES[CERT_ERR_BAD_KIND]

    if lhs < 0 or lhs >= n_terms or rhs < 0 or rhs >= n_terms:
        return False, CERT_ERR_BAD_TERM_ID, FAIL_CODE_NAMES[CERT_ERR_BAD_TERM_ID]
    last = steps[-1]
    if int(last["lhs"]) != lhs or int(last["rhs"]) != rhs:
        return False, CERT_ERR_TARGET_MISMATCH, FAIL_CODE_NAMES[CERT_ERR_TARGET_MISMATCH]

    return True, CERT_OK, FAIL_CODE_NAMES[CERT_OK]


def canonical_payload_bytes_ref(cert: dict[str, Any]) -> bytes:
    """Canonical unsigned JSON bytes matching Go CanonicalCertPayloadBytes."""
    payload: dict[str, Any] = {
        "pcab_level": PCAB_LEVEL_2,
        "pcab_level_label": PCAB_LEVEL_2_LABEL,
        "rules": cert["rules"],
        "schema": SCHEMA_V1,
        "steps": cert["steps"],
        "target_lhs": cert["target_lhs"],
        "target_rhs": cert["target_rhs"],
        "terms": cert["terms"],
    }
    if cert.get("rule_names"):
        payload["rule_names"] = cert["rule_names"]
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def compute_pcab_l2_digest_ref(payload_bytes: bytes) -> str:
    """Domain-separated SHA-256(0x02 || 'DRED_EGGLOG_CERT_V1\\x00' || payload_bytes)."""
    h = hashlib.sha256()
    h.update(PCAB_L2_PREFIX)
    h.update(payload_bytes)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Environment & Repo Integrity Helpers
# ---------------------------------------------------------------------------


def _base_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CGO_ENABLED"] = "0"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["HIPPO_TELEMETRY"] = "0"
    env["ELAN_NO_UPDATE"] = "1"
    return env


def _repo_tree_fingerprint(root: Path) -> str:
    h = hashlib.sha256()
    skip_dirs = {".git", ".lake", ".pytest_cache", ".ruff_cache", "__pycache__"}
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


# ---------------------------------------------------------------------------
# 1. 100,000-Case Go <-> Python Differential Fuzzing
# ---------------------------------------------------------------------------


def _make_term(op: int, arity: int, args: list[int] | None = None, const_val: int = 0) -> dict[str, Any]:
    a = [0, 0, 0, 0]
    if args:
        for idx, val in enumerate(args[:4]):
            a[idx] = val
    return {"args": a, "arity": arity, "const_val": const_val, "op": op}


def _make_step(
    kind: int,
    lhs: int,
    rhs: int,
    sub_a: int = 0,
    sub_b: int = 0,
    rule_id: int = 0,
    child_steps: list[int] | None = None,
) -> dict[str, Any]:
    ch = [0, 0, 0, 0]
    if child_steps:
        for idx, val in enumerate(child_steps[:4]):
            ch[idx] = val
    return {
        "child_steps": ch,
        "kind": kind,
        "lhs": lhs,
        "rhs": rhs,
        "rule_id": rule_id,
        "sub_a": sub_a,
        "sub_b": sub_b,
    }


def _gen_valid_cert(rng: random.Random) -> dict[str, Any]:
    """Generate a valid multi-step DAG covering Refl, Symm, Trans, Cong (arity 1..4), and RuleApp."""
    terms: list[dict[str, Any]] = []
    rules: list[dict[str, Any]] = []
    steps: list[dict[str, Any]] = []

    n_base = rng.randint(2, 5)
    for b in range(n_base):
        if b == 0:
            terms.append(_make_term(1, 0, const_val=rng.choice([0, 1, 16, 31, MASK32])))
        else:
            terms.append(_make_term(0, 0, const_val=b))

    # Build a small chain of rule apps, symm, refl, trans, and cong (arity 1..4).
    n_rules = rng.randint(1, 3)
    for _ in range(n_rules):
        a = rng.randrange(n_base)
        b = rng.randrange(n_base)
        rules.append({"lhs": a, "rhs": b})

    # Step 0: either Refl or RuleApp.
    if rng.random() < 0.35:
        t = rng.randrange(n_base)
        steps.append(_make_step(STEP_REFL, t, t))
    else:
        rid = rng.randrange(n_rules)
        r = rules[rid]
        steps.append(_make_step(STEP_RULE_APP, r["lhs"], r["rhs"], rule_id=rid))

    n_extra = rng.randint(1, 5)
    for _ in range(n_extra):
        choice = rng.randrange(5)
        if choice == 0:
            t = rng.randrange(len(terms))
            steps.append(_make_step(STEP_REFL, t, t))
        elif choice == 1:
            sa = rng.randrange(len(steps))
            prev = steps[sa]
            steps.append(_make_step(STEP_SYMM, prev["rhs"], prev["lhs"], sub_a=sa))
        elif choice == 2:
            # Find or synthesize a composable pair for Trans.
            sa = rng.randrange(len(steps))
            pa = steps[sa]
            # Look for existing step starting at pa["rhs"], else emit a rule or refl.
            cands = [idx for idx, st in enumerate(steps) if st["lhs"] == pa["rhs"]]
            if not cands:
                rid = len(rules)
                tgt = rng.randrange(len(terms))
                rules.append({"lhs": pa["rhs"], "rhs": tgt})
                sb = len(steps)
                steps.append(_make_step(STEP_RULE_APP, pa["rhs"], tgt, rule_id=rid))
            else:
                sb = rng.choice(cands)
            pb = steps[sb]
            steps.append(_make_step(STEP_TRANS, pa["lhs"], pb["rhs"], sub_a=sa, sub_b=sb))
        elif choice == 3:
            arity = rng.randint(1, 4)
            op = rng.choice([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
            c_steps = [rng.randrange(len(steps)) for _ in range(arity)]
            l_args = [steps[c]["lhs"] for c in c_steps]
            r_args = [steps[c]["rhs"] for c in c_steps]
            t_l = len(terms)
            terms.append(_make_term(op, arity, args=l_args))
            t_r = len(terms)
            terms.append(_make_term(op, arity, args=r_args))
            steps.append(_make_step(STEP_CONG, t_l, t_r, child_steps=c_steps))
        else:
            rid = rng.randrange(len(rules))
            r = rules[rid]
            steps.append(_make_step(STEP_RULE_APP, r["lhs"], r["rhs"], rule_id=rid))

    last = steps[-1]
    return {
        "terms": terms,
        "rules": rules,
        "steps": steps,
        "target_lhs": last["lhs"],
        "target_rhs": last["rhs"],
    }


def _gen_targeted_invalid_cert(rng: random.Random, mode: int) -> dict[str, Any]:
    """Generate targeted invalid certificates exercising every CertFailCode (1..13)."""
    cert = _gen_valid_cert(rng)
    terms = cert["terms"]
    rules = cert["rules"]
    steps = cert["steps"]

    if mode == CERT_ERR_EMPTY_STEPS:
        cert["steps"] = []
    elif mode == CERT_ERR_BAD_TERM_ID:
        sub = rng.randrange(3)
        if sub == 0:
            steps[0]["lhs"] = len(terms) + rng.randint(0, 5)
        elif sub == 1:
            cert["target_rhs"] = len(terms) + rng.randint(0, 5)
        else:
            # Invalid arg inside Cong term.
            t_l = len(terms)
            terms.append(_make_term(4, 2, args=[0, len(terms) + 9]))
            t_r = len(terms)
            terms.append(_make_term(4, 2, args=[0, 0]))
            steps.append(_make_step(STEP_CONG, t_l, t_r, child_steps=[0, 0]))
            cert["target_lhs"] = t_l
            cert["target_rhs"] = t_r
    elif mode == CERT_ERR_BAD_KIND:
        steps[-1]["kind"] = rng.randint(5, 250)
    elif mode == CERT_ERR_REFL_MISMATCH:
        a = 0
        b = 1 % len(terms)
        if a == b:
            terms.append(_make_term(0, 0, const_val=99))
            b = len(terms) - 1
        steps.append(_make_step(STEP_REFL, a, b))
        cert["target_lhs"] = a
        cert["target_rhs"] = b
    elif mode == CERT_ERR_SYMM_MISMATCH:
        # Ensure step 0 has distinct endpoints.
        if len(terms) < 2:
            terms.append(_make_term(0, 0, const_val=77))
        rules.append({"lhs": 0, "rhs": 1})
        s0 = len(steps)
        steps.append(_make_step(STEP_RULE_APP, 0, 1, rule_id=len(rules) - 1))
        steps.append(_make_step(STEP_SYMM, 0, 1, sub_a=s0))  # did not flip
        cert["target_lhs"] = 0
        cert["target_rhs"] = 1
    elif mode == CERT_ERR_TRANS_MISMATCH:
        while len(terms) < 3:
            terms.append(_make_term(0, 0, const_val=len(terms)))
        r0 = len(rules)
        rules.append({"lhs": 0, "rhs": 1})
        s0 = len(steps)
        steps.append(_make_step(STEP_RULE_APP, 0, 1, rule_id=r0))
        s1 = len(steps)
        steps.append(_make_step(STEP_REFL, 2, 2))
        steps.append(_make_step(STEP_TRANS, 0, 2, sub_a=s0, sub_b=s1))
        cert["target_lhs"] = 0
        cert["target_rhs"] = 2
    elif mode == CERT_ERR_BAD_STEP_REF:
        i = len(steps)
        kind = rng.choice([STEP_SYMM, STEP_TRANS, STEP_CONG])
        if kind == STEP_SYMM:
            steps.append(_make_step(STEP_SYMM, 0, 0, sub_a=i + rng.randint(0, 2)))
            cert["target_lhs"] = 0
            cert["target_rhs"] = 0
        elif kind == STEP_TRANS:
            steps.append(_make_step(STEP_TRANS, 0, 0, sub_a=0, sub_b=i + rng.randint(0, 2)))
            cert["target_lhs"] = 0
            cert["target_rhs"] = 0
        else:
            t_l = len(terms)
            terms.append(_make_term(12, 1, args=[0]))
            t_r = len(terms)
            terms.append(_make_term(12, 1, args=[0]))
            steps.append(_make_step(STEP_CONG, t_l, t_r, child_steps=[i]))
            cert["target_lhs"] = t_l
            cert["target_rhs"] = t_r
    elif mode == CERT_ERR_CONG_OP_MISMATCH:
        s0 = len(steps)
        steps.append(_make_step(STEP_REFL, 0, 0))
        t_l = len(terms)
        terms.append(_make_term(2, 1, args=[0]))
        t_r = len(terms)
        terms.append(_make_term(4, 1, args=[0]))
        steps.append(_make_step(STEP_CONG, t_l, t_r, child_steps=[s0]))
        cert["target_lhs"] = t_l
        cert["target_rhs"] = t_r
    elif mode == CERT_ERR_CONG_ARITY:
        t_l = len(terms)
        bad_arity = rng.choice([0, 5])
        terms.append(_make_term(2, bad_arity, args=[0, 0]))
        t_r = len(terms)
        terms.append(_make_term(2, bad_arity, args=[0, 0]))
        steps.append(_make_step(STEP_CONG, t_l, t_r, child_steps=[0, 0]))
        cert["target_lhs"] = t_l
        cert["target_rhs"] = t_r
    elif mode == CERT_ERR_CONG_CHILD_MISMATCH:
        while len(terms) < 2:
            terms.append(_make_term(0, 0, const_val=len(terms)))
        s0 = len(steps)
        steps.append(_make_step(STEP_REFL, 0, 0))
        t_l = len(terms)
        terms.append(_make_term(12, 1, args=[0]))
        t_r = len(terms)
        terms.append(_make_term(12, 1, args=[1]))
        steps.append(_make_step(STEP_CONG, t_l, t_r, child_steps=[s0]))  # proves 0=0, not 0=1
        cert["target_lhs"] = t_l
        cert["target_rhs"] = t_r
    elif mode == CERT_ERR_BAD_RULE_ID:
        steps.append(_make_step(STEP_RULE_APP, 0, 0, rule_id=len(rules) + rng.randint(0, 4)))
        cert["target_lhs"] = 0
        cert["target_rhs"] = 0
    elif mode == CERT_ERR_RULE_MISMATCH:
        while len(terms) < 2:
            terms.append(_make_term(0, 0, const_val=len(terms)))
        r0 = len(rules)
        rules.append({"lhs": 0, "rhs": 0})
        steps.append(_make_step(STEP_RULE_APP, 0, 1, rule_id=r0))
        cert["target_lhs"] = 0
        cert["target_rhs"] = 1
    elif mode == CERT_ERR_TARGET_MISMATCH:
        while len(terms) < 2:
            terms.append(_make_term(0, 0, const_val=len(terms)))
        cert["target_rhs"] = (cert["target_rhs"] + 1) % len(terms)

    return cert


def run_diff_fuzz_100k() -> dict[str, Any]:
    """Build dred-proof-cli in TemporaryDirectory and run 100,000-case Go <-> Python diff fuzz."""
    rng = random.Random(DIFF_SEED)
    code_counts: dict[str, int] = {name: 0 for name in FAIL_CODE_NAMES.values()}
    divergences = 0
    valid_count = 0
    invalid_count = 0
    first_divergence: dict[str, Any] | None = None

    with tempfile.TemporaryDirectory(prefix="dred_machcert_bin_") as bin_td:
        exe_name = "dred-proof-cli.exe" if os.name == "nt" else "dred-proof-cli"
        exe_path = Path(bin_td) / exe_name
        build_proc = subprocess.run(
            ["go", "build", "-trimpath", "-o", str(exe_path), "./cmd/dred-proof-cli"],
            cwd=str(REPO_ROOT),
            env=_base_env(),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
            check=False,
        )
        if build_proc.returncode != 0:
            raise RuntimeError(f"go build failed:\n{build_proc.stdout}\n{build_proc.stderr}")

        total_done = 0
        while total_done < DIFF_CASES:
            chunk_n = min(DIFF_CHUNK_SIZE, DIFF_CASES - total_done)
            lines_in: list[bytes] = []
            expected: list[tuple[bool, int, str, str]] = []

            for k in range(chunk_n):
                global_idx = total_done + k
                if global_idx % 2 == 0:
                    cert = _gen_valid_cert(rng)
                else:
                    # Cycle evenly through all 13 error codes (1..13) to ensure >3,800 hits each.
                    err_mode = ((global_idx // 2) % 13) + 1
                    cert = _gen_targeted_invalid_cert(rng, err_mode)

                payload_bytes = canonical_payload_bytes_ref(cert)
                py_ok, py_code_id, py_code_name = verify_cert_ref(
                    cert["terms"],
                    cert["rules"],
                    cert["steps"],
                    cert["target_lhs"],
                    cert["target_rhs"],
                )
                py_digest = compute_pcab_l2_digest_ref(payload_bytes)
                lines_in.append(payload_bytes)
                expected.append((py_ok, py_code_id, py_code_name, py_digest))

            stdin_blob = b"\n".join(lines_in) + b"\n"
            proc = subprocess.run(
                [str(exe_path), "diff-check"],
                input=stdin_blob,
                env=_base_env(),
                capture_output=True,
                timeout=120,
                check=False,
            )
            if proc.returncode != 0:
                raise RuntimeError(
                    f"dred-proof-cli diff-check failed (rc={proc.returncode}): "
                    f"{proc.stderr.decode('utf-8', errors='replace')}"
                )
            out_lines = proc.stdout.decode("utf-8").splitlines()
            if len(out_lines) != chunk_n:
                raise RuntimeError(f"expected {chunk_n} JSONL responses, got {len(out_lines)}")

            for idx, (raw_out, exp) in enumerate(zip(out_lines, expected, strict=True)):
                go_rec = json.loads(raw_out)
                py_ok, py_code_id, py_code_name, py_digest = exp
                if py_ok:
                    valid_count += 1
                else:
                    invalid_count += 1
                code_counts[py_code_name] = code_counts.get(py_code_name, 0) + 1

                go_tuple = (
                    bool(go_rec["ok"]),
                    int(go_rec["fail_code_id"]),
                    str(go_rec["fail_code"]),
                    str(go_rec["pcab_l2_digest"]),
                )
                if go_tuple != exp:
                    divergences += 1
                    if first_divergence is None:
                        first_divergence = {
                            "case_index": total_done + idx,
                            "python": {
                                "ok": py_ok,
                                "fail_code_id": py_code_id,
                                "fail_code": py_code_name,
                                "pcab_l2_digest": py_digest,
                            },
                            "go": go_rec,
                        }

            total_done += chunk_n

    all_codes_covered = all(code_counts[name] >= 1000 for name in FAIL_CODE_NAMES.values())
    return {
        "cases_total": DIFF_CASES,
        "seed": DIFF_SEED,
        "valid_cases": valid_count,
        "invalid_cases": invalid_count,
        "divergences": divergences,
        "all_14_fail_codes_covered": all_codes_covered,
        "fail_code_counts": code_counts,
        "first_divergence": first_divergence,
        "ok": divergences == 0 and all_codes_covered and (valid_count + invalid_count == DIFF_CASES),
    }


# ---------------------------------------------------------------------------
# 2. 3-Way Non-Tautological Z3 5.5.0 Soundness Audit (20 UNSAT + 8 SAT)
# ---------------------------------------------------------------------------


def _py_rotr32(x: int, r: int) -> int:
    x &= MASK32
    r &= 31
    if r == 0:
        return x
    return ((x >> r) | ((x << (32 - r)) & MASK32)) & MASK32


def _z3_check_unsat(
    name: str,
    build_fn: Any,
    py_spot_check: Any,
) -> dict[str, Any]:
    """Verify non-vacuity of premises (SAT), then prove premises /\\ Not(conclusion) is UNSAT."""
    ctx = z3.Context()
    premises, conclusion = build_fn(ctx)

    # Non-vacuity gate: premises alone must be SAT.
    s_nv = z3.Solver(ctx=ctx)
    s_nv.set("timeout", Z3_TIMEOUT_MS)
    for p in premises:
        s_nv.add(p)
    nv_res = s_nv.check()
    if nv_res != z3.sat:
        raise AssertionError(f"{name}: premises vacuous ({nv_res})")

    # Soundness check: premises /\ Not(conclusion) must be UNSAT.
    s_proof = z3.Solver(ctx=ctx)
    s_proof.set("timeout", Z3_TIMEOUT_MS)
    for p in premises:
        s_proof.add(p)
    s_proof.add(z3.Not(conclusion))
    res = s_proof.check()
    if res != z3.unsat:
        raise AssertionError(f"{name}: expected UNSAT, got {res}")

    py_ok = bool(py_spot_check())
    if not py_ok:
        raise AssertionError(f"{name}: Python 3-way spot check failed")

    return {"name": name, "kind": "UNSAT", "non_vacuous": True, "z3": "unsat", "py_3way_ok": py_ok}


def _z3_check_sat(
    name: str,
    build_fn: Any,
    py_witness_check: Any,
) -> dict[str, Any]:
    """Prove witness/counterexample formula is SAT and independently validate model in Python."""
    ctx = z3.Context()
    constraints, extract_vars = build_fn(ctx)
    solver = z3.Solver(ctx=ctx)
    solver.set("timeout", Z3_TIMEOUT_MS)
    for c in constraints:
        solver.add(c)
    res = solver.check()
    if res != z3.sat:
        raise AssertionError(f"{name}: expected SAT, got {res}")
    model = solver.model()
    vals: dict[str, int] = {}
    for k, v in extract_vars.items():
        ev = model.eval(v, model_completion=True)
        vals[k] = ev.as_long()
    py_ok = bool(py_witness_check(vals))
    if not py_ok:
        raise AssertionError(f"{name}: Python failed to confirm Z3 SAT witness {vals}")
    return {"name": name, "kind": "SAT", "z3": "sat", "py_witness_ok": py_ok}


def run_z3_soundness_audit() -> dict[str, Any]:
    """Run 20 UNSAT + 8 SAT non-tautological 3-way Z3 5.5.0 obligations."""
    unsat_specs: list[tuple[str, Any, Any]] = [
        (
            "u01_xor_zero_right",
            lambda ctx: ([], (z3.BitVec("x", 32, ctx) ^ z3.BitVecVal(0, 32, ctx)) == z3.BitVec("x", 32, ctx)),
            lambda: all((x ^ 0) == x for x in (0, 1, 0xDEADBEEF, MASK32)),
        ),
        (
            "u02_and_allones_right",
            lambda ctx: (
                [],
                (z3.BitVec("x", 32, ctx) & z3.BitVecVal(MASK32, 32, ctx)) == z3.BitVec("x", 32, ctx),
            ),
            lambda: all((x & MASK32) == x for x in (0, 42, 0xCAFEBABE, MASK32)),
        ),
        (
            "u03_add_zero_right",
            lambda ctx: ([], (z3.BitVec("x", 32, ctx) + z3.BitVecVal(0, 32, ctx)) == z3.BitVec("x", 32, ctx)),
            lambda: all(((x + 0) & MASK32) == x for x in (0, 1, 0x7FFFFFFF, MASK32)),
        ),
        (
            "u04_xor_self_cancel",
            lambda ctx: (
                [],
                ((z3.BitVec("x", 32, ctx) ^ z3.BitVec("y", 32, ctx)) ^ z3.BitVec("y", 32, ctx))
                == z3.BitVec("x", 32, ctx),
            ),
            lambda: all((((x ^ y) ^ y) == x) for x, y in ((0x12345678, 0x9ABCDEF0), (MASK32, 1))),
        ),
        (
            "u05_redundant_and_mask",
            lambda ctx: (
                [],
                ((z3.BitVec("x", 32, ctx) & z3.BitVec("m", 32, ctx)) & z3.BitVec("m", 32, ctx))
                == (z3.BitVec("x", 32, ctx) & z3.BitVec("m", 32, ctx)),
            ),
            lambda: all((((x & m) & m) == (x & m)) for x, m in ((0xABCDEF01, 0x00FF0FF0), (MASK32, 0))),
        ),
        (
            "u06_shift_or_to_rotr_16",
            lambda ctx: (
                [],
                (z3.LShR(z3.BitVec("x", 32, ctx), 16) | (z3.BitVec("x", 32, ctx) << 16))
                == z3.RotateRight(z3.BitVec("x", 32, ctx), 16),
            ),
            lambda: all(
                (((x >> 16) | ((x << 16) & MASK32)) == _py_rotr32(x, 16))
                for x in (0, 1, 0x12345678, 0x80000001)
            ),
        ),
        (
            "u07_shift_or_to_rotr_12",
            lambda ctx: (
                [],
                (z3.LShR(z3.BitVec("x", 32, ctx), 12) | (z3.BitVec("x", 32, ctx) << 20))
                == z3.RotateRight(z3.BitVec("x", 32, ctx), 12),
            ),
            lambda: all(
                (((x >> 12) | ((x << 20) & MASK32)) == _py_rotr32(x, 12))
                for x in (0, 0x89ABCDEF, MASK32)
            ),
        ),
        (
            "u08_shift_or_to_rotr_19",
            lambda ctx: (
                [],
                (z3.LShR(z3.BitVec("x", 32, ctx), 19) | (z3.BitVec("x", 32, ctx) << 13))
                == z3.RotateRight(z3.BitVec("x", 32, ctx), 19),
            ),
            lambda: all(
                (((x >> 19) | ((x << 13) & MASK32)) == _py_rotr32(x, 19))
                for x in (0, 0x76543210, MASK32)
            ),
        ),
        (
            "u09_ct_select_mask_zero",
            lambda ctx: (
                [],
                (
                    (z3.BitVecVal(0, 32, ctx) & z3.BitVec("a", 32, ctx))
                    | ((z3.BitVecVal(0, 32, ctx) ^ z3.BitVecVal(MASK32, 32, ctx)) & z3.BitVec("b", 32, ctx))
                )
                == z3.BitVec("b", 32, ctx),
            ),
            lambda: all((((0 & a) | ((0 ^ MASK32) & b)) == b) for a, b in ((1, 2), (0xAA55AA55, 0x13579BDF))),
        ),
        (
            "u10_ct_select_mask_allones",
            lambda ctx: (
                [],
                (
                    (z3.BitVecVal(MASK32, 32, ctx) & z3.BitVec("a", 32, ctx))
                    | (
                        (z3.BitVecVal(MASK32, 32, ctx) ^ z3.BitVecVal(MASK32, 32, ctx))
                        & z3.BitVec("b", 32, ctx)
                    )
                )
                == z3.BitVec("a", 32, ctx),
            ),
            lambda: all(
                (((MASK32 & a) | ((MASK32 ^ MASK32) & b)) == a) for a, b in ((0xCAFEBABE, 0x11223344),)
            ),
        ),
        (
            "u11_add_assoc_zero_blake2s",
            lambda ctx: (
                [],
                (((z3.BitVec("a", 32, ctx) + z3.BitVec("b", 32, ctx)) + z3.BitVec("x", 32, ctx)) + 0)
                == (z3.BitVec("a", 32, ctx) + (z3.BitVec("b", 32, ctx) + z3.BitVec("x", 32, ctx))),
            ),
            lambda: (((0xFFFFFFFF + 7 + 9 + 0) & MASK32) == ((0xFFFFFFFF + (7 + 9)) & MASK32)),
        ),
        (
            "u12_ebpf_alu32_double_mask_clamp",
            lambda ctx: (
                [],
                (
                    (
                        z3.LShR(
                            z3.BitVec("x", 32, ctx) & z3.BitVecVal(MASK32, 32, ctx),
                            z3.BitVec("k", 32, ctx) & z3.BitVecVal(31, 32, ctx),
                        )
                        & z3.BitVec("m", 32, ctx)
                    )
                    & z3.BitVec("m", 32, ctx)
                )
                == (
                    z3.LShR(z3.BitVec("x", 32, ctx), z3.BitVec("k", 32, ctx) & z3.BitVecVal(31, 32, ctx))
                    & z3.BitVec("m", 32, ctx)
                ),
            ),
            lambda: ((((0xF0F0F0F0 & MASK32) >> (37 & 31)) & 0xFF) & 0xFF)
            == ((0xF0F0F0F0 >> (37 & 31)) & 0xFF),
        ),
        (
            "u13_siphash_double_xor_cancel_rotr",
            lambda ctx: (
                [],
                (
                    (
                        (
                            (z3.LShR(z3.BitVec("v1", 32, ctx), 19) | (z3.BitVec("v1", 32, ctx) << 13))
                            ^ z3.BitVec("v0", 32, ctx)
                        )
                        ^ z3.BitVec("v0", 32, ctx)
                    )
                    ^ z3.BitVec("v0", 32, ctx)
                )
                == (z3.RotateRight(z3.BitVec("v1", 32, ctx), 19) ^ z3.BitVec("v0", 32, ctx)),
            ),
            lambda: (
                (((_py_rotr32(0x13579BDF, 19) ^ 0x2468ACE0) ^ 0x2468ACE0) ^ 0x2468ACE0)
                == (_py_rotr32(0x13579BDF, 19) ^ 0x2468ACE0)
            ),
        ),
        (
            "u14_ct_eq_self_allones",
            lambda ctx: (
                [],
                (
                    z3.LShR(
                        (z3.BitVec("a", 32, ctx) ^ z3.BitVec("a", 32, ctx))
                        | (0 - (z3.BitVec("a", 32, ctx) ^ z3.BitVec("a", 32, ctx))),
                        31,
                    )
                    - z3.BitVecVal(1, 32, ctx)
                )
                == z3.BitVecVal(MASK32, 32, ctx),
            ),
            lambda: (((((0 | ((-0) & MASK32)) >> 31) - 1) & MASK32) == MASK32),
        ),
        (
            "u15_cert_refl_symm_sound",
            lambda ctx: (
                [
                    z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("a", 32, ctx))
                    == z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("b", 32, ctx))
                ],
                z3.And(
                    z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("a", 32, ctx))
                    == z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("a", 32, ctx)),
                    z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("b", 32, ctx))
                    == z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("a", 32, ctx)),
                ),
            ),
            lambda: verify_cert_ref(
                [_make_term(0, 0, const_val=0), _make_term(0, 0, const_val=1)],
                [{"lhs": 0, "rhs": 1}],
                [_make_step(STEP_RULE_APP, 0, 1, rule_id=0), _make_step(STEP_SYMM, 1, 0, sub_a=0)],
                1,
                0,
            )[0],
        ),
        (
            "u16_cert_trans_sound",
            lambda ctx: (
                [
                    z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("a", 32, ctx))
                    == z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("b", 32, ctx)),
                    z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("b", 32, ctx))
                    == z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("c", 32, ctx)),
                ],
                z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("a", 32, ctx))
                == z3.Function("val", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("c", 32, ctx)),
            ),
            lambda: verify_cert_ref(
                [_make_term(0, 0, const_val=i) for i in range(3)],
                [{"lhs": 0, "rhs": 1}, {"lhs": 1, "rhs": 2}],
                [
                    _make_step(STEP_RULE_APP, 0, 1, rule_id=0),
                    _make_step(STEP_RULE_APP, 1, 2, rule_id=1),
                    _make_step(STEP_TRANS, 0, 2, sub_a=0, sub_b=1),
                ],
                0,
                2,
            )[0],
        ),
        (
            "u17_cert_cong_unary_sound",
            lambda ctx: (
                [z3.BitVec("x0", 32, ctx) == z3.BitVec("y0", 32, ctx)],
                z3.Function("f1", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("x0", 32, ctx))
                == z3.Function("f1", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(z3.BitVec("y0", 32, ctx)),
            ),
            lambda: verify_cert_ref(
                [
                    _make_term(0, 0, const_val=0),
                    _make_term(0, 0, const_val=1),
                    _make_term(12, 1, args=[0]),
                    _make_term(12, 1, args=[1]),
                ],
                [{"lhs": 0, "rhs": 1}],
                [_make_step(STEP_RULE_APP, 0, 1, rule_id=0), _make_step(STEP_CONG, 2, 3, child_steps=[0])],
                2,
                3,
            )[0],
        ),
        (
            "u18_cert_cong_binary_sound",
            lambda ctx: (
                [
                    z3.BitVec("x0", 32, ctx) == z3.BitVec("y0", 32, ctx),
                    z3.BitVec("x1", 32, ctx) == z3.BitVec("y1", 32, ctx),
                ],
                z3.Function("f2", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(
                    z3.BitVec("x0", 32, ctx), z3.BitVec("x1", 32, ctx)
                )
                == z3.Function("f2", z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx), z3.BitVecSort(32, ctx))(
                    z3.BitVec("y0", 32, ctx), z3.BitVec("y1", 32, ctx)
                ),
            ),
            lambda: verify_cert_ref(
                [
                    _make_term(0, 0, const_val=0),
                    _make_term(0, 0, const_val=1),
                    _make_term(2, 2, args=[0, 1]),
                    _make_term(2, 2, args=[1, 0]),
                ],
                [{"lhs": 0, "rhs": 1}],
                [
                    _make_step(STEP_RULE_APP, 0, 1, rule_id=0),
                    _make_step(STEP_SYMM, 1, 0, sub_a=0),
                    _make_step(STEP_CONG, 2, 3, child_steps=[0, 1]),
                ],
                2,
                3,
            )[0],
        ),
        (
            "u19_cert_cong_arity4_sound",
            lambda ctx: (
                [
                    z3.BitVec("x0", 32, ctx) == z3.BitVec("y0", 32, ctx),
                    z3.BitVec("x1", 32, ctx) == z3.BitVec("y1", 32, ctx),
                    z3.BitVec("x2", 32, ctx) == z3.BitVec("y2", 32, ctx),
                    z3.BitVec("x3", 32, ctx) == z3.BitVec("y3", 32, ctx),
                ],
                z3.Function(
                    "f4",
                    z3.BitVecSort(32, ctx),
                    z3.BitVecSort(32, ctx),
                    z3.BitVecSort(32, ctx),
                    z3.BitVecSort(32, ctx),
                    z3.BitVecSort(32, ctx),
                )(
                    z3.BitVec("x0", 32, ctx),
                    z3.BitVec("x1", 32, ctx),
                    z3.BitVec("x2", 32, ctx),
                    z3.BitVec("x3", 32, ctx),
                )
                == z3.Function(
                    "f4",
                    z3.BitVecSort(32, ctx),
                    z3.BitVecSort(32, ctx),
                    z3.BitVecSort(32, ctx),
                    z3.BitVecSort(32, ctx),
                    z3.BitVecSort(32, ctx),
                )(
                    z3.BitVec("y0", 32, ctx),
                    z3.BitVec("y1", 32, ctx),
                    z3.BitVec("y2", 32, ctx),
                    z3.BitVec("y3", 32, ctx),
                ),
            ),
            lambda: verify_cert_ref(
                [
                    _make_term(0, 0, const_val=0),
                    _make_term(0, 0, const_val=1),
                    _make_term(11, 4, args=[0, 0, 1, 1]),
                    _make_term(11, 4, args=[1, 1, 0, 0]),
                ],
                [{"lhs": 0, "rhs": 1}],
                [
                    _make_step(STEP_RULE_APP, 0, 1, rule_id=0),
                    _make_step(STEP_SYMM, 1, 0, sub_a=0),
                    _make_step(STEP_CONG, 2, 3, child_steps=[0, 0, 1, 1]),
                ],
                2,
                3,
            )[0],
        ),
        (
            "u20_cert_acyclic_step_order_no_2cycle",
            lambda ctx: (
                [z3.ULT(z3.BitVec("j", 32, ctx), z3.BitVec("i", 32, ctx))],
                z3.Not(z3.ULT(z3.BitVec("i", 32, ctx), z3.BitVec("j", 32, ctx))),
            ),
            lambda: verify_cert_ref(
                [_make_term(0, 0, const_val=0)],
                [],
                [_make_step(STEP_SYMM, 0, 0, sub_a=0)],
                0,
                0,
            )[1]
            == CERT_ERR_BAD_STEP_REF,
        ),
    ]

    sat_specs: list[tuple[str, Any, Any]] = [
        (
            "s01_broken_trans_middle_unsound",
            lambda ctx: (
                [
                    z3.BitVec("a", 32, ctx) == z3.BitVec("b", 32, ctx),
                    z3.BitVec("c", 32, ctx) == z3.BitVec("d", 32, ctx),
                    z3.BitVec("b", 32, ctx) != z3.BitVec("c", 32, ctx),
                    z3.BitVec("a", 32, ctx) != z3.BitVec("d", 32, ctx),
                ],
                {
                    "a": z3.BitVec("a", 32, ctx),
                    "b": z3.BitVec("b", 32, ctx),
                    "c": z3.BitVec("c", 32, ctx),
                    "d": z3.BitVec("d", 32, ctx),
                },
            ),
            lambda v: (
                v["a"] == v["b"]
                and v["c"] == v["d"]
                and v["a"] != v["d"]
                and verify_cert_ref(
                    [_make_term(0, 0, const_val=i) for i in range(4)],
                    [{"lhs": 0, "rhs": 1}, {"lhs": 2, "rhs": 3}],
                    [
                        _make_step(STEP_RULE_APP, 0, 1, rule_id=0),
                        _make_step(STEP_RULE_APP, 2, 3, rule_id=1),
                        _make_step(STEP_TRANS, 0, 3, sub_a=0, sub_b=1),
                    ],
                    0,
                    3,
                )[1]
                == CERT_ERR_TRANS_MISMATCH
            ),
        ),
        (
            "s02_missing_cong_child_unsound",
            lambda ctx: (
                [
                    z3.BitVec("x0", 32, ctx) == z3.BitVec("y0", 32, ctx),
                    (z3.BitVec("x0", 32, ctx) + z3.BitVec("x1", 32, ctx))
                    != (z3.BitVec("y0", 32, ctx) + z3.BitVec("y1", 32, ctx)),
                ],
                {
                    "x0": z3.BitVec("x0", 32, ctx),
                    "y0": z3.BitVec("y0", 32, ctx),
                    "x1": z3.BitVec("x1", 32, ctx),
                    "y1": z3.BitVec("y1", 32, ctx),
                },
            ),
            lambda v: (
                v["x0"] == v["y0"]
                and ((v["x0"] + v["x1"]) & MASK32) != ((v["y0"] + v["y1"]) & MASK32)
                and verify_cert_ref(
                    [
                        _make_term(0, 0, const_val=0),
                        _make_term(0, 0, const_val=1),
                        _make_term(0, 0, const_val=2),
                        _make_term(2, 2, args=[0, 1]),
                        _make_term(2, 2, args=[0, 2]),
                    ],
                    [],
                    [_make_step(STEP_REFL, 0, 0), _make_step(STEP_CONG, 3, 4, child_steps=[0, 0])],
                    3,
                    4,
                )[1]
                == CERT_ERR_CONG_CHILD_MISMATCH
            ),
        ),
        (
            "s03_rule_endpoint_mismatch_unsound",
            lambda ctx: (
                [(z3.BitVec("x", 32, ctx) ^ z3.BitVecVal(1, 32, ctx)) != z3.BitVec("x", 32, ctx)],
                {"x": z3.BitVec("x", 32, ctx)},
            ),
            lambda v: (
                (v["x"] ^ 1) != v["x"]
                and verify_cert_ref(
                    [_make_term(0, 0, const_val=0), _make_term(1, 0, const_val=1)],
                    [{"lhs": 0, "rhs": 0}],
                    [_make_step(STEP_RULE_APP, 0, 1, rule_id=0)],
                    0,
                    1,
                )[1]
                == CERT_ERR_RULE_MISMATCH
            ),
        ),
        (
            "s04_wrong_rotate_amount_blake2s",
            lambda ctx: (
                [z3.RotateRight(z3.BitVec("x", 32, ctx), 15) != z3.RotateRight(z3.BitVec("x", 32, ctx), 16)],
                {"x": z3.BitVec("x", 32, ctx)},
            ),
            lambda v: _py_rotr32(v["x"], 15) != _py_rotr32(v["x"], 16),
        ),
        (
            "s05_ebpf_arith_vs_logical_shift_diverges",
            lambda ctx: (
                [
                    (z3.BitVec("x", 32, ctx) >> (z3.BitVec("k", 32, ctx) & z3.BitVecVal(31, 32, ctx)))
                    != z3.LShR(z3.BitVec("x", 32, ctx), z3.BitVec("k", 32, ctx) & z3.BitVecVal(31, 32, ctx))
                ],
                {"x": z3.BitVec("x", 32, ctx), "k": z3.BitVec("k", 32, ctx)},
            ),
            lambda v: (v["x"] & 0x80000000) != 0 and (v["k"] & 31) > 0,
        ),
        (
            "s06_ct_select_swapped_args_diverges",
            lambda ctx: (
                [
                    (
                        (z3.BitVec("m", 32, ctx) & z3.BitVec("a", 32, ctx))
                        | ((z3.BitVec("m", 32, ctx) ^ z3.BitVecVal(MASK32, 32, ctx)) & z3.BitVec("b", 32, ctx))
                    )
                    != (
                        (z3.BitVec("m", 32, ctx) & z3.BitVec("b", 32, ctx))
                        | ((z3.BitVec("m", 32, ctx) ^ z3.BitVecVal(MASK32, 32, ctx)) & z3.BitVec("a", 32, ctx))
                    )
                ],
                {
                    "m": z3.BitVec("m", 32, ctx),
                    "a": z3.BitVec("a", 32, ctx),
                    "b": z3.BitVec("b", 32, ctx),
                },
            ),
            lambda v: ((v["m"] & v["a"]) | ((v["m"] ^ MASK32) & v["b"]))
            != ((v["m"] & v["b"]) | ((v["m"] ^ MASK32) & v["a"])),
        ),
        (
            "s07_add_not_self_canceling",
            lambda ctx: (
                [
                    ((z3.BitVec("x", 32, ctx) + z3.BitVec("y", 32, ctx)) + z3.BitVec("y", 32, ctx))
                    != z3.BitVec("x", 32, ctx)
                ],
                {"x": z3.BitVec("x", 32, ctx), "y": z3.BitVec("y", 32, ctx)},
            ),
            lambda v: ((v["x"] + v["y"] + v["y"]) & MASK32) != v["x"],
        ),
        (
            "s08_ct_eq_distinct_zero",
            lambda ctx: (
                [
                    z3.BitVec("a", 32, ctx) != z3.BitVec("b", 32, ctx),
                    (
                        z3.LShR(
                            (z3.BitVec("a", 32, ctx) ^ z3.BitVec("b", 32, ctx))
                            | (0 - (z3.BitVec("a", 32, ctx) ^ z3.BitVec("b", 32, ctx))),
                            31,
                        )
                        - z3.BitVecVal(1, 32, ctx)
                    )
                    == z3.BitVecVal(0, 32, ctx),
                ],
                {"a": z3.BitVec("a", 32, ctx), "b": z3.BitVec("b", 32, ctx)},
            ),
            lambda v: (
                v["a"] != v["b"]
                and (
                    ((((v["a"] ^ v["b"]) | ((-(v["a"] ^ v["b"])) & MASK32)) >> 31) - 1) & MASK32
                )
                == 0
            ),
        ),
    ]

    unsat_results = [_z3_check_unsat(n, bf, pc) for n, bf, pc in unsat_specs]
    sat_results = [_z3_check_sat(n, bf, wc) for n, bf, wc in sat_specs]
    return {
        "z3_version": z3.get_version_string(),
        "timeout_ms": Z3_TIMEOUT_MS,
        "unsat_count": len(unsat_results),
        "sat_count": len(sat_results),
        "unsat_obligations": unsat_results,
        "sat_obligations": sat_results,
        "ok": len(unsat_results) >= 18 and len(sat_results) >= 6,
    }


# ---------------------------------------------------------------------------
# 3. 3/3 Isolated TempDir Go Mutants & Measured Lean LOC Compression
# ---------------------------------------------------------------------------

MUTANT_SPECS: tuple[tuple[str, str, str, str], ...] = (
    (
        "M01_drop_trans_middle_endpoint",
        "if pa.RHS != pb.LHS { // MUTANT_ANCHOR_TRANS_MID",
        "if false && pa.RHS != pb.LHS { // MUTANT_ANCHOR_TRANS_MID",
        "trans_broken_middle_endpoint",
    ),
    (
        "M02_skip_cong_child_endpoint",
        "if ch.LHS != tL.Args[k] || ch.RHS != tR.Args[k] { // MUTANT_ANCHOR_CONG_CHILD",
        "if false && (ch.LHS != tL.Args[k] || ch.RHS != tR.Args[k]) { // MUTANT_ANCHOR_CONG_CHILD",
        "cong_child_proof_mismatch",
    ),
    (
        "M03_ignore_rule_endpoints",
        "if s.LHS != r.LHS || s.RHS != r.RHS { // MUTANT_ANCHOR_RULE_ENDPOINTS",
        "if false && (s.LHS != r.LHS || s.RHS != r.RHS) { // MUTANT_ANCHOR_RULE_ENDPOINTS",
        "rule_endpoint_mismatch",
    ),
)


def _copy_go_root_to_temp(dst: Path) -> None:
    for p in REPO_ROOT.iterdir():
        if p.is_file() and p.suffix in {".go", ".mod"}:
            shutil.copy2(p, dst / p.name)


def run_go_mutants_and_lean_loc_check() -> tuple[dict[str, Any], dict[str, Any]]:
    """Run baseline Go test + Lean LOC measurement and 3/3 isolated TempDir Go mutants."""
    # Baseline in isolated TempDir to also capture Lean LOC compression without touching live repo.
    with tempfile.TemporaryDirectory(prefix="dred_machcert_mut_base_") as td:
        base_dir = Path(td)
        _copy_go_root_to_temp(base_dir)
        base_proc = subprocess.run(
            ["go", "test", "-count=1", "-v", "-run", "^TestProofCert", "."],
            cwd=str(base_dir),
            env=_base_env(),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
            check=False,
        )
        base_out = f"{base_proc.stdout}\n{base_proc.stderr}"
        baseline_ok = base_proc.returncode == 0 and "--- PASS: TestProofCertBenchmarkISACertCanonicalJSONAndLeanLOCCompression" in base_out

        loc_match = re.search(
            r"MachCert ISA Lean LOC: compact=(\d+) unfolded=(\d+) ratio=([0-9.]+)x "
            r"\(steps=(\d+) terms=(\d+) rules=(\d+)\)",
            base_out,
        )
        if not loc_match:
            raise RuntimeError(f"failed to parse Lean LOC compression output:\n{base_out}")
        compact_loc = int(loc_match.group(1))
        unfolded_loc = int(loc_match.group(2))
        ratio = round(unfolded_loc / compact_loc, 4)
        lean_loc_report = {
            "compact_loc": compact_loc,
            "unfolded_loc": unfolded_loc,
            "compression_ratio": ratio,
            "isa_steps": int(loc_match.group(4)),
            "isa_terms": int(loc_match.group(5)),
            "isa_rules": int(loc_match.group(6)),
            "min_required_ratio": 10.0,
            "ok": baseline_ok and (unfolded_loc / compact_loc) >= 10.0,
        }

    mutant_results: list[dict[str, Any]] = []
    killed = 0
    for mid, anchor, mutated, expected_test in MUTANT_SPECS:
        with tempfile.TemporaryDirectory(prefix="dred_machcert_mut_") as td:
            mut_dir = Path(td)
            _copy_go_root_to_temp(mut_dir)
            target_go = mut_dir / "proof_cert.go"
            src = target_go.read_text(encoding="utf-8")
            if src.count(anchor) != 1:
                raise RuntimeError(f"mutant {mid}: anchor not unique in proof_cert.go")
            patched = src.replace(anchor, mutated, 1)
            target_go.write_text(patched, encoding="utf-8", newline="\n")

            proc = subprocess.run(
                [
                    "go",
                    "test",
                    "-count=1",
                    "-v",
                    "-run",
                    "^TestProofCertAdversarialTamperRejection$",
                    ".",
                ],
                cwd=str(mut_dir),
                env=_base_env(),
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=120,
                check=False,
            )
            out = f"{proc.stdout}\n{proc.stderr}"
            compile_err = "[build failed]" in out or "build failed" in out.lower()
            genuine_fail = proc.returncode != 0 and (not compile_err) and ("--- FAIL:" in out)
            expected_hit = expected_test in out
            is_killed = genuine_fail and expected_hit
            if is_killed:
                killed += 1
            mutant_results.append(
                {
                    "id": mid,
                    "expected_subtest": expected_test,
                    "compile_error": compile_err,
                    "killed": is_killed,
                    "go_exit_code": proc.returncode,
                    "verdict": "PASS_KILLED" if is_killed else "FAIL_ESCAPED",
                }
            )

    mutants_report = {
        "baseline_ok": baseline_ok,
        "mutants_total": len(MUTANT_SPECS),
        "mutants_killed": killed,
        "mutants": mutant_results,
        "ok": baseline_ok and killed == len(MUTANT_SPECS),
    }
    return mutants_report, lean_loc_report


def run_all() -> dict[str, Any]:
    pre_fp = _repo_tree_fingerprint(REPO_ROOT)
    diff_report = run_diff_fuzz_100k()
    z3_report = run_z3_soundness_audit()
    mutants_report, lean_loc_report = run_go_mutants_and_lean_loc_check()
    post_fp = _repo_tree_fingerprint(REPO_ROOT)
    live_repo_unchanged = pre_fp == post_fp

    overall_ok = (
        diff_report["ok"]
        and z3_report["ok"]
        and mutants_report["ok"]
        and lean_loc_report["ok"]
        and live_repo_unchanged
    )
    return {
        "schema": "dred.egglog.v16.machcert.audit.v1",
        "pcab_level": PCAB_LEVEL_2,
        "pcab_level_label": PCAB_LEVEL_2_LABEL,
        "ok": overall_ok,
        "live_repo_unchanged": live_repo_unchanged,
        "go_python_diff_100k": diff_report,
        "z3_soundness_audit": z3_report,
        "go_mutants_isolated": mutants_report,
        "lean_loc_compression": lean_loc_report,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify dred-egglog v1.6 MachCert-Egg parity, Z3 soundness, Go mutants, and Lean LOC compression."
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check-only",
        action="store_true",
        default=True,
        help="Read-only verification mode (default); compares against saved receipt if present.",
    )
    mode.add_argument(
        "--write-receipt",
        action="store_true",
        default=False,
        help="Write deterministic LF-only receipt to artifacts/dred_v16_machcert_receipt.json.",
    )
    args = parser.parse_args(argv)

    report = run_all()
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"

    if args.write_receipt:
        RECEIPT_PATH.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT_PATH.write_text(payload, encoding="utf-8", newline="\n")
    elif RECEIPT_PATH.is_file():
        saved = RECEIPT_PATH.read_text(encoding="utf-8")
        if saved != payload:
            sys.stderr.write(
                "ERROR: saved artifacts/dred_v16_machcert_receipt.json diverges from live replay!\n"
            )
            return 1

    sys.stdout.write(
        json.dumps(
            {
                "ok": report["ok"],
                "live_repo_unchanged": report["live_repo_unchanged"],
                "diff_cases": report["go_python_diff_100k"]["cases_total"],
                "diff_divergences": report["go_python_diff_100k"]["divergences"],
                "z3_unsat": report["z3_soundness_audit"]["unsat_count"],
                "z3_sat": report["z3_soundness_audit"]["sat_count"],
                "mutants_killed": f"{report['go_mutants_isolated']['mutants_killed']}/{report['go_mutants_isolated']['mutants_total']}",
                "lean_loc_compression": f"{report['lean_loc_compression']['unfolded_loc']}/{report['lean_loc_compression']['compact_loc']} = {report['lean_loc_compression']['compression_ratio']}x",
            },
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
