"""Governance, Dual-TCB, Palomar comparator, pin, and leak tests for SkillCert-Frontier."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from scripts.build_comparator import collect_file_sha256, compute_comparator_hash
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary

REPO_ROOT = Path(__file__).resolve().parent.parent
EXPECTED_CORE_SHA = "6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9"


def test_dual_tcb_boundary_and_20_hard_negatives() -> None:
    rep = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.015)
    assert rep["ok"] is True
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["lean_holes_count"] == 0
    assert rep["python_violations_count"] == 0
    assert rep["strata_4_project_owned"]["tier1_ratio"] <= 0.015
    assert rep["stratum_5_vendored_canon"]["vendored_canon_loc"] > 4500

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["total_cases"] == 20
    assert st["passed_cases"] == 20


def test_vendored_constellation_core_sha256_exact() -> None:
    vendor = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    raw = vendor.read_bytes()
    assert b"\r\n" not in raw
    assert len(raw) == 285720
    assert raw.count(b"\n") == 6392
    assert hashlib.sha256(raw).hexdigest() == EXPECTED_CORE_SHA


def test_comparator_mirror_and_hashes_exact() -> None:
    comp_root = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    comp_sub = json.loads((REPO_ROOT / "comparator" / "skillcert.json").read_text(encoding="utf-8"))
    assert comp_root == comp_sub
    assert comp_root["permitted_axioms"] == ["propext"]
    assert comp_root["comparator_hash"] == compute_comparator_hash(REPO_ROOT)
    assert comp_root["file_sha256"] == collect_file_sha256(REPO_ROOT)
    assert len(comp_root["theorem_names"]) == 111


def test_eight_neg_controls_present() -> None:
    neg_files = sorted((REPO_ROOT / "lean" / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 8
    for nf in neg_files:
        assert nf.name == nf.name.lower()


def test_zero_host_path_leaks_and_lf_hygiene() -> None:
    leak_re = re.compile(
        r"(C:[\\/]Users[\\/]|/Users/|AppData\\Local|C:[\\/]Antigravity|jdend)", re.I
    )
    skip = {".git", ".lake", "__pycache__", ".pytest_cache", ".ruff_cache"}
    for p in sorted(REPO_ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(REPO_ROOT).as_posix()
        if rel == "tests/test_red_team_and_governance.py" or (
            skip & set(p.relative_to(REPO_ROOT).parts)
        ):
            continue
        if p.suffix in {".lean", ".py", ".json", ".yaml", ".yml", ".md", ".txt", ".cff", ".toml"}:
            raw = p.read_bytes()
            assert b"\r\n" not in raw, f"CRLF found in {rel}"
            txt = raw.decode("utf-8")
            if rel in {"CITATION.cff", "codemeta.json", "pyproject.toml", "SECURITY.md"}:
                txt = txt.replace("jdendres93@gmail.com", "")
            assert not leak_re.search(txt), f"Host path leak in {rel}"


def test_llms_txt_budget_and_governance_files() -> None:
    llms = REPO_ROOT / "llms.txt"
    assert llms.is_file()
    assert len(llms.read_bytes()) <= 2560
    for req in (
        "README.md",
        "LICENSE",
        "LICENSE-DATA-CC0",
        "LICENSE-DOCS-CC-BY-4.0",
        "CITATION.cff",
        ".zenodo.json",
        "codemeta.json",
        "formalization.yaml",
        "AGENTS.md",
        "SECURITY.md",
        "SHA256SUMS.txt",
        "paper/skillcert_frontier.md",
        "docs/REPORT.md",
        "docs/TRUSTED_BASE.md",
        "assets/hero-light.svg",
        "assets/hero-dark.svg",
        ".github/workflows/ci.yml",
    ):
        assert (REPO_ROOT / req).is_file(), f"Missing required file: {req}"
