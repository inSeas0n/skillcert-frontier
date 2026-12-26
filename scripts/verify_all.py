#!/usr/bin/env python3
"""Deterministic single-entry verifier for SkillCert-Frontier (`arXiv:2611.40028`).

Emits a deterministic JSON report (`artifacts/verify_all_report.json`) with ZERO volatile
timestamps or `elapsed_sec` fields so repeated `--strict` runs produce 0 git diff.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from comparator.verify_parity import verify_golden_parity  # noqa: E402
from scripts.build_comparator import (  # noqa: E402
    collect_file_sha256,
    compute_comparator_hash,
)
from scripts.channel1_connectome_audit import run_channel1_audit  # noqa: E402
from scripts.trust_audit import (  # noqa: E402
    run_hard_negative_self_tests,
    scan_trust_boundary,
)

EXPECTED_CORE_VERSION = "1.8.0"
EXPECTED_CORE_SHA256 = "6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9"
EXPECTED_CORE_BYTES = 285720
EXPECTED_TOTAL_VECTORS = 144
EXPECTED_CHALLENGE_PINS = 111
EXPECTED_VERIFY_AXIOMS_PINS = 170
EXPECTED_NEG_FILES = 8
REQUIRED_SHA256SUM_PATHS = {
    "lean/Vendor/ConstellationCoreSingle.lean",
    "comparator.json",
    "comparator/skillcert.json",
    "artifacts/golden_vectors.json",
    "artifacts/constellation_core_pin.json",
    "python/skill_cert.py",
    "comparator/verify_parity.py",
    "scripts/trust_audit.py",
    "scripts/verify_all.py",
}

BAD_NEG_ERROR_MARKERS = (
    "unknown module prefix",
    "unknown identifier",
    "object file",
    "no such file",
    "unexpected token",
    "expected command",
    "failed to synthesize",
)


def _lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def run_lean_checks(repo: Path) -> dict[str, Any]:
    lean_dir = repo / "lean"
    env = os.environ.copy()
    env.update(
        {
            "CUDA_VISIBLE_DEVICES": "-1",
            "ELAN_NO_UPDATE": "1",
            "HIPPO_TELEMETRY": "0",
            "CONNECTOME_DISABLE_LEDGER": "1",
            "PYTHONUTF8": "1",
            "PYTHONDONTWRITEBYTECODE": "1",
        }
    )

    build = subprocess.run(
        ["lake", "build"], cwd=str(lean_dir), env=env, text=True, capture_output=True
    )
    va = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
    )
    ch = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "Challenge.lean",
        ],
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
    )

    emit = subprocess.run(
        ["lake", "exe", "emit_golden_vectors", "--stdout"],
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
    )
    disk_gv = (repo / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8")
    emit_norm = emit.stdout.replace("\r\n", "\n")
    emit_parity = (emit.returncode == 0) and (emit_norm == disk_gv)

    neg_dir = lean_dir / "neg"
    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    neg_results: list[dict[str, Any]] = []
    neg_all_refuted = len(neg_files) == EXPECTED_NEG_FILES
    for nf in neg_files:
        proc = subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(nf),
            ],
            cwd=str(lean_dir),
            env=env,
            text=True,
            capture_output=True,
        )
        combined = (proc.stdout + "\n" + proc.stderr).lower()
        has_bad = any(tok in combined for tok in BAD_NEG_ERROR_MARKERS)
        genuine = (
            (proc.returncode != 0)
            and (not has_bad)
            and ("proved that the proposition" in combined)
        )
        if not genuine:
            neg_all_refuted = False
        neg_results.append({"file": nf.name, "rc": proc.returncode, "genuine_refutation": genuine})

    va_txt = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    ch_txt = (lean_dir / "Challenge.lean").read_text(encoding="utf-8")
    va_zero = len(re.findall(r"does not depend on any axioms -/", va_txt))
    va_propext = len(re.findall(r"depends on axioms: \[propext\] -/", va_txt))
    ch_zero = len(re.findall(r"does not depend on any axioms -/", ch_txt))
    ch_propext = len(re.findall(r"depends on axioms: \[propext\] -/", ch_txt))
    ch_examples = len(re.findall(r"^example\b", ch_txt, re.M))

    ok = (
        build.returncode == 0
        and va.returncode == 0
        and ch.returncode == 0
        and emit_parity
        and neg_all_refuted
        and (va_zero + va_propext) == EXPECTED_VERIFY_AXIOMS_PINS
        and (ch_zero + ch_propext) == EXPECTED_CHALLENGE_PINS
    )
    return {
        "ok": ok,
        "lake_build_rc": build.returncode,
        "verify_axioms_rc": va.returncode,
        "challenge_rc": ch.returncode,
        "emit_stdout_matches_disk": emit_parity,
        "verify_axioms_pins": {
            "zero_axiom": va_zero,
            "propext_only": va_propext,
            "total": va_zero + va_propext,
        },
        "challenge_pins": {
            "examples": ch_examples,
            "zero_axiom": ch_zero,
            "propext_only": ch_propext,
            "total": ch_zero + ch_propext,
        },
        "neg_controls_total": len(neg_results),
        "neg_controls_genuine_refuted": sum(1 for r in neg_results if r["genuine_refutation"]),
        "neg_controls": neg_results,
    }


def verify_comparator_and_pin(repo: Path) -> dict[str, Any]:
    pin = json.loads(
        (repo / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8")
    )
    vendor_file = repo / pin["vendored_path"]
    vendor_bytes = vendor_file.read_bytes()
    vendor_sha = hashlib.sha256(vendor_bytes).hexdigest()
    pin_ok = (
        pin["version"] == EXPECTED_CORE_VERSION
        and vendor_sha == EXPECTED_CORE_SHA256 == pin["sha256"]
        and len(vendor_bytes) == EXPECTED_CORE_BYTES == pin["bytes"]
    )

    comp_root = json.loads((repo / "comparator.json").read_text(encoding="utf-8"))
    comp_mirror = json.loads(
        (repo / "comparator" / "skillcert.json").read_text(encoding="utf-8")
    )
    mirror_ok = comp_root == comp_mirror

    recomputed_hash = compute_comparator_hash(repo)
    hash_ok = comp_root.get("comparator_hash") == recomputed_hash

    expected_files = collect_file_sha256(repo)
    actual_map = comp_root.get("file_sha256", {})
    keyset_ok = set(actual_map.keys()) == set(expected_files.keys())
    sha_mismatches: list[str] = []
    for rel, expected in expected_files.items():
        if actual_map.get(rel) != expected:
            sha_mismatches.append(rel)

    sha_file = repo / "SHA256SUMS.txt"
    sha256sums_entries = 0
    sha256sums_mismatches: list[str] = []
    sha256sums_seen: set[str] = set()
    if sha_file.is_file():
        for raw_line in sha_file.read_text(encoding="utf-8").splitlines():
            line = raw_line.strip()
            if not line:
                continue
            parts = line.split("  ", 1)
            if len(parts) != 2:
                sha256sums_mismatches.append(f"malformed:{line}")
                continue
            digest, rel = parts
            sha256sums_entries += 1
            sha256sums_seen.add(rel)
            target = repo / rel
            if not target.is_file() or _lf_sha256(target) != digest:
                sha256sums_mismatches.append(rel)
    missing_req = sorted(REQUIRED_SHA256SUM_PATHS - sha256sums_seen)
    sha256sums_ok = (
        sha_file.is_file()
        and sha256sums_entries > 0
        and len(sha256sums_mismatches) == 0
        and len(missing_req) == 0
    )

    return {
        "ok": (
            pin_ok
            and mirror_ok
            and hash_ok
            and keyset_ok
            and len(sha_mismatches) == 0
            and sha256sums_ok
        ),
        "core_pin_verified": pin_ok,
        "comparator_mirror_equal": mirror_ok,
        "comparator_hash_recomputed_match": hash_ok,
        "comparator_keyset_exact": keyset_ok,
        "comparator_hash": comp_root.get("comparator_hash", ""),
        "comparator_files_checked": len(expected_files),
        "comparator_sha_mismatches": sha_mismatches,
        "sha256sums_verified": sha256sums_ok,
        "sha256sums_entries": sha256sums_entries,
        "sha256sums_mismatches": sha256sums_mismatches,
        "sha256sums_missing_required": missing_req,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Deterministic single-entry verifier for SkillCert-Frontier"
    )
    ap.add_argument("--strict", action="store_true", help="Exit nonzero on any check failure")
    ap.add_argument("--write", default="", help="Optional output JSON path")
    args = ap.parse_args(argv)

    lean_res = run_lean_checks(REPO_ROOT)
    parity_res = verify_golden_parity(REPO_ROOT / "artifacts" / "golden_vectors.json")
    tcb_res = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.015)
    tcb_st = run_hard_negative_self_tests()
    comp_res = verify_comparator_and_pin(REPO_ROOT)
    ch1_res = run_channel1_audit(force_fixture=True)

    all_ok = all(
        [
            lean_res["ok"],
            parity_res["ok"] and parity_res["total_vectors"] == EXPECTED_TOTAL_VECTORS,
            tcb_res["ok"],
            tcb_st["ok"],
            comp_res["ok"],
            ch1_res["ok"],
        ]
    )
    report: dict[str, Any] = {
        "schema_version": "skillcert.verify_all.v1",
        "ok": all_ok,
        "verdict": "PASS_ALL_VERIFIED" if all_ok else "FAIL_VERIFICATION",
        "gpu_vram_mib": 0,
        "lean": lean_res,
        "golden_parity": parity_res,
        "dual_tcb": {
            "ok": tcb_res["ok"] and tcb_st["ok"],
            "anti_goodhart_vendor_excluded": tcb_res["anti_goodhart_vendor_excluded"],
            "strata_4_project_owned": tcb_res["strata_4_project_owned"],
            "stratum_5_vendored_canon": tcb_res["stratum_5_vendored_canon"],
            "self_test_passed": tcb_st["passed_cases"],
            "self_test_total": tcb_st["total_cases"],
        },
        "comparator_and_pin": comp_res,
        "channel1_ci_fixture": {
            "ok": ch1_res["ok"],
            "verdict": ch1_res["verdict"],
            "scenarios_evaluated": ch1_res["scenarios_evaluated"],
            "false_admissions": ch1_res["false_admissions"],
        },
    }

    text = json.dumps(report, indent=2) + "\n"
    if args.write:
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    if args.strict and not all_ok:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
