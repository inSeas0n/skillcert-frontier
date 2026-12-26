#!/usr/bin/env python3
"""Anti-Goodhart Dual-TCB boundary auditor (Lean + Python AST) and hard-negative self-test
for SkillCert-Frontier (`arXiv:2611.40028`).

Enforces:
- 4-strata project-owned partition:
    Stratum 1 (Tier-1 SecuritySpec): lean/SkillCert/Spec/SecuritySpec.lean (<= 1.5% owned)
    Stratum 2 (Tier-2 Models):       lean/SkillCert/Spec/{BettingMartingale,StoppedEBH,
                                       LineageELond,ResubmissionPrice,CommitReveal}.lean
    Stratum 3 (Disjoint Proofs):     remaining lean/**/*.lean (excluding Vendor/ and lean/neg/)
    Stratum 4 (Safe Host Code):      python/*.py, comparator/*.py, scripts/*.py, tests/*.py
- Stratum 5 (Vendored Shared Proof Canon): lean/Vendor/ConstellationCoreSingle.lean (`v1.8.0`)
  STRICTLY EXCLUDED from both Tier-1 numerator and denominator.
- Exact 0-LOC delta vs `rc trust-audit boundary` across both Lean and Python, combined with
  zero-exemption Python `ast` security scanning and comment/string-aware Lean hole detection.
"""

from __future__ import annotations

import argparse
import ast
import json
import re
import tempfile
from pathlib import Path
from typing import Any

TIER1_FILES = {"lean/SkillCert/Spec/SecuritySpec.lean"}
TIER2_FILES = {
    "lean/SkillCert/Spec/BettingMartingale.lean",
    "lean/SkillCert/Spec/StoppedEBH.lean",
    "lean/SkillCert/Spec/LineageELond.lean",
    "lean/SkillCert/Spec/ResubmissionPrice.lean",
    "lean/SkillCert/Spec/CommitReveal.lean",
}
VENDOR_PREFIX = "lean/Vendor/"
EXCLUDED_DIRS = {
    ".git",
    ".lake",
    "target",
    ".venv",
    "venv",
    "node_modules",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    ".mypy_cache",
    "dist",
    "build",
    ".tox",
    ".eggs",
    "out",
    "tmp",
    "bin",
}

LEAN_HOLE_RE = re.compile(
    r"\b(sorry|sorryAx|admit|native_decide|ofReduceBool|trustCompiler|implemented_by"
    r"|axiom|unsafe|opaque|partial|extern|csimp)\b"
)
LEAN_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\n])|[^'\\\n])'")
LEAN_RAW_STR_START_RE = re.compile(r'r(#+)"')
PY_FORBIDDEN_MODULES = {"importlib", "pickle", "_pickle", "cPickle", "marshal", "ctypes"}
PY_FORBIDDEN_BUILTINS = {"eval", "exec", "compile", "__import__"}
PY_FORBIDDEN_OS_ATTRS = {
    "system",
    "popen",
    "execl",
    "execle",
    "execlp",
    "execlpe",
    "execv",
    "execve",
    "execvp",
    "execvpe",
    "spawnl",
    "spawnle",
    "spawnlp",
    "spawnlpe",
    "spawnv",
    "spawnve",
    "spawnvp",
    "spawnvpe",
}
PY_FORBIDDEN_GETATTR_NAMES = PY_FORBIDDEN_BUILTINS | PY_FORBIDDEN_OS_ATTRS | {"loads", "load"}


def strip_lean_lines(text: str) -> list[tuple[int, str, str]]:
    """Return 1-indexed `(line_no, raw_line, stripped_code)` matching `rc trust-audit boundary`."""
    raw_lines = text.splitlines()
    out: list[tuple[int, str, str]] = []
    block_depth = 0
    in_str = False
    raw_str_hashes: int | None = None
    for idx, raw in enumerate(raw_lines, start=1):
        buf: list[str] = []
        i = 0
        n = len(raw)
        while i < n:
            ch = raw[i]
            nxt = raw[i + 1] if i + 1 < n else ""
            if block_depth > 0:
                if ch == "/" and nxt == "-":
                    block_depth += 1
                    i += 2
                    continue
                if ch == "-" and nxt == "/":
                    block_depth -= 1
                    i += 2
                    continue
                i += 1
                continue
            if raw_str_hashes is not None:
                close_seq = '"' + ("#" * raw_str_hashes)
                if raw.startswith(close_seq, i):
                    buf.append(close_seq)
                    i += len(close_seq)
                    raw_str_hashes = None
                else:
                    buf.append(" ")
                    i += 1
                continue
            if in_str:
                if ch == "\\" and i + 1 < n:
                    buf.append("  ")
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                    buf.append('"')
                else:
                    buf.append(" ")
                i += 1
                continue
            if ch == "-" and nxt == "-":
                break
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "r" and (i == 0 or not (raw[i - 1].isalnum() or raw[i - 1] in "_'")):
                rm = LEAN_RAW_STR_START_RE.match(raw, i)
                if rm is not None:
                    hashes = len(rm.group(1))
                    buf.append(rm.group(0))
                    raw_str_hashes = hashes
                    i = rm.end()
                    continue
            if ch == "'" and (i == 0 or not (raw[i - 1].isalnum() or raw[i - 1] in "_'")):
                cm = LEAN_CHAR_LIT_RE.match(raw, i)
                if cm is not None:
                    buf.append(" " * (cm.end() - i))
                    i = cm.end()
                    continue
            if ch == '"':
                in_str = True
                buf.append('"')
                i += 1
                continue
            buf.append(ch)
            i += 1
        out.append((idx, raw, "".join(buf)))
    return out


def strip_python_lines(text: str) -> list[tuple[int, str, str]]:
    """Return 1-indexed `(line_no, raw_line, stripped_code)` matching `rc trust-audit boundary`."""
    raw_lines = text.splitlines()
    out: list[tuple[int, str, str]] = []
    triple_delim: str | None = None
    for idx, raw in enumerate(raw_lines, start=1):
        buf: list[str] = []
        i = 0
        n = len(raw)
        in_quote: str | None = None
        while i < n:
            ch = raw[i]
            if triple_delim is not None:
                if raw[i : i + 3] == triple_delim:
                    triple_delim = None
                    i += 3
                else:
                    i += 1
                continue
            if in_quote is not None:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == in_quote:
                    in_quote = None
                    buf.append(ch)
                else:
                    buf.append(" ")
                i += 1
                continue
            if ch in ("'", '"') and raw[i : i + 3] == ch * 3:
                triple_delim = ch * 3
                i += 3
                continue
            if ch in ("'", '"'):
                in_quote = ch
                buf.append(ch)
                i += 1
                continue
            if ch == "#":
                break
            buf.append(ch)
            i += 1
        out.append((idx, raw, "".join(buf)))
    return out


def scan_python_ast_and_loc(src: str) -> tuple[int, list[str]]:
    """Count Python LOC identically to `rc trust-audit boundary` AND audit AST for unsafe ops."""
    stripped = strip_python_lines(src)
    loc = sum(1 for _, _, code in stripped if code.strip())
    hits: list[str] = []
    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        return loc, [f"L{exc.lineno or 0}: syntax error {exc.msg}"]

    mod_aliases: dict[str, str] = {}
    sym_aliases: dict[str, tuple[str, str]] = {}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                bound = alias.asname or root_mod
                mod_aliases[bound] = root_mod
                if root_mod in PY_FORBIDDEN_MODULES:
                    hits.append(f"L{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod in PY_FORBIDDEN_MODULES:
                hits.append(f"L{node.lineno}: forbidden import-from {node.module}")
            for alias in node.names:
                bound = alias.asname or alias.name
                sym_aliases[bound] = (root_mod, alias.name)
                if root_mod == "os" and alias.name in PY_FORBIDDEN_OS_ATTRS:
                    hits.append(f"L{node.lineno}: forbidden import-from os.{alias.name}")
                elif root_mod == "builtins" and alias.name in PY_FORBIDDEN_BUILTINS:
                    hits.append(f"L{node.lineno}: forbidden import-from builtins.{alias.name}")

    for node in ast.walk(tree):
        if isinstance(node, ast.Name):
            if node.id in PY_FORBIDDEN_BUILTINS:
                hits.append(f"L{node.lineno}: forbidden builtin ref {node.id}")
            elif node.id in sym_aliases:
                rmod, sym = sym_aliases[node.id]
                if rmod == "os" and sym in PY_FORBIDDEN_OS_ATTRS:
                    hits.append(f"L{node.lineno}: forbidden aliased os.{sym} ({node.id})")
                elif rmod == "builtins" and sym in PY_FORBIDDEN_BUILTINS:
                    hits.append(f"L{node.lineno}: forbidden aliased builtins.{sym} ({node.id})")
        elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            resolved_mod = mod_aliases.get(node.value.id, node.value.id)
            if resolved_mod == "os" and node.attr in PY_FORBIDDEN_OS_ATTRS:
                hits.append(f"L{node.lineno}: forbidden attr {resolved_mod}.{node.attr}")
            elif resolved_mod == "builtins" and node.attr in PY_FORBIDDEN_BUILTINS:
                hits.append(f"L{node.lineno}: forbidden attr builtins.{node.attr}")
            elif resolved_mod in PY_FORBIDDEN_MODULES:
                hits.append(f"L{node.lineno}: forbidden module attr {resolved_mod}.{node.attr}")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "getattr":
                if node.args and isinstance(node.args[0], ast.Name):
                    target_mod = mod_aliases.get(node.args[0].id, node.args[0].id)
                    if target_mod in ({"builtins", "os"} | PY_FORBIDDEN_MODULES):
                        hits.append(f"L{node.lineno}: forbidden getattr on {target_mod}")
                if (
                    len(node.args) >= 2
                    and isinstance(node.args[1], ast.Constant)
                    and isinstance(node.args[1].value, str)
                    and node.args[1].value in PY_FORBIDDEN_GETATTR_NAMES
                ):
                    hits.append(
                        f"L{node.lineno}: forbidden getattr target {node.args[1].value!r}"
                    )
            for kw in node.keywords:
                if kw.arg == "shell" and not (
                    isinstance(kw.value, ast.Constant) and kw.value.value in (False, None)
                ):
                    hits.append(f"L{node.lineno}: forbidden non-False shell= kwarg")
    return loc, hits


def _should_skip(rel_parts: tuple[str, ...]) -> bool:
    return any(p in EXCLUDED_DIRS for p in rel_parts)


def scan_trust_boundary(repo_root: Path, *, max_tier1_ratio: float = 0.015) -> dict[str, Any]:
    """Scan repo and produce Anti-Goodhart Dual-TCB report (4-strata owned + Stratum 5 vendor)."""
    repo = repo_root.resolve()
    tier1_loc = 0
    tier2_loc = 0
    proof_lean_loc = 0
    safe_host_loc = 0
    vendored_loc = 0
    lean_holes: list[dict[str, Any]] = []
    py_violations: list[dict[str, Any]] = []
    per_file: list[dict[str, Any]] = []

    for p in sorted(repo.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(repo)
        if _should_skip(rel.parts):
            continue
        rel_posix = rel.as_posix()
        if rel_posix.startswith("lean/neg/"):
            continue
        if p.suffix == ".lean":
            raw = p.read_text(encoding="utf-8")
            stripped = strip_lean_lines(raw)
            loc = sum(1 for _, _, code in stripped if code.strip())
            for lineno, _, code in stripped:
                for m in LEAN_HOLE_RE.finditer(code):
                    lean_holes.append({"file": rel_posix, "line": lineno, "token": m.group(1)})
            if rel_posix.startswith(VENDOR_PREFIX):
                stratum = "stratum5_vendored_canon"
                vendored_loc += loc
            elif rel_posix in TIER1_FILES:
                stratum = "stratum1_tier1_spec"
                tier1_loc += loc
            elif rel_posix in TIER2_FILES:
                stratum = "stratum2_tier2_model"
                tier2_loc += loc
            else:
                stratum = "stratum3_disjoint_proofs"
                proof_lean_loc += loc
            per_file.append({"file": rel_posix, "stratum": stratum, "code_loc": loc})
        elif p.suffix == ".py":
            raw = p.read_text(encoding="utf-8")
            loc, hits = scan_python_ast_and_loc(raw)
            for h in hits:
                py_violations.append({"file": rel_posix, "detail": h})
            safe_host_loc += loc
            per_file.append({"file": rel_posix, "stratum": "stratum4_safe_host", "code_loc": loc})

    project_owned_loc = tier1_loc + tier2_loc + proof_lean_loc + safe_host_loc
    total_lean_loc = tier1_loc + tier2_loc + proof_lean_loc + vendored_loc
    full_repo_loc = project_owned_loc + vendored_loc
    tier1_ratio = (tier1_loc / project_owned_loc) if project_owned_loc > 0 else 1.0
    full_ratio = (tier1_loc / full_repo_loc) if full_repo_loc > 0 else 1.0
    passed = (
        (project_owned_loc > 0)
        and (tier1_ratio <= max_tier1_ratio)
        and (len(lean_holes) == 0)
        and (len(py_violations) == 0)
    )
    return {
        "schema_version": "skillcert.dual_tcb.v1",
        "ok": passed,
        "passed": passed,
        "anti_goodhart_vendor_excluded": True,
        "max_tier1_ratio": max_tier1_ratio,
        "files_scanned_project": sum(
            1 for f in per_file if f["stratum"] != "stratum5_vendored_canon"
        ),
        "files_scanned_total": len(per_file),
        "total_lean_loc": total_lean_loc,
        "strata_4_project_owned": {
            "tier1_spec_loc": tier1_loc,
            "tier2_model_loc": tier2_loc,
            "disjoint_proof_lean_loc": proof_lean_loc,
            "safe_host_python_loc": safe_host_loc,
            "total_project_owned_loc": project_owned_loc,
            "tier1_ratio": round(tier1_ratio, 6),
            "tier1_percent": round(tier1_ratio * 100.0, 4),
        },
        "stratum_5_vendored_canon": {
            "vendored_canon_loc": vendored_loc,
            "full_repo_loc": full_repo_loc,
            "full_repo_tier1_ratio": round(full_ratio, 6),
            "full_repo_tier1_percent": round(full_ratio * 100.0, 4),
        },
        "lean_holes_count": len(lean_holes),
        "lean_holes": lean_holes,
        "python_violations_count": len(py_violations),
        "python_violations": py_violations,
        "per_file": per_file,
    }


def run_hard_negative_self_tests() -> dict[str, Any]:
    """Execute 20 hard-negative scanner self-tests proving anti-Goodhart & AST/Lean resilience."""
    cases: list[tuple[str, bool]] = []

    def _lean_flagged(src: str) -> bool:
        code = "\n".join(c for _, _, c in strip_lean_lines(src))
        return bool(LEAN_HOLE_RE.search(code))

    # 1. Anti-Goodhart: 600-LOC vendored canon MUST NOT rescue a >5% project-owned Tier-1 breach.
    with tempfile.TemporaryDirectory() as td:
        r = Path(td)
        (r / "lean" / "SkillCert" / "Spec").mkdir(parents=True)
        (r / "lean" / "Vendor").mkdir(parents=True)
        (r / "lean" / "SkillCert" / "Spec" / "SecuritySpec.lean").write_text(
            "\n".join(f"def spec_{i} : Nat := {i}" for i in range(10)) + "\n", encoding="utf-8"
        )
        (r / "lean" / "SkillCert" / "Proof.lean").write_text(
            "\n".join(f"theorem t_{i} : True := trivial" for i in range(40)) + "\n",
            encoding="utf-8",
        )
        (r / "lean" / "Vendor" / "ConstellationCoreSingle.lean").write_text(
            "\n".join(f"def v_{i} : Nat := {i}" for i in range(600)) + "\n", encoding="utf-8"
        )
        rep = scan_trust_boundary(r, max_tier1_ratio=0.05)
        cases.append(
            (
                "anti_goodhart_vendor_excluded",
                (not rep["passed"]) and rep["strata_4_project_owned"]["tier1_ratio"] == 0.2,
            )
        )

    # 2-4. Lean lexer edge cases (string "--", char quote, primed identifier)
    cases.append(
        (
            "reject_lean_sorry_after_string_double_dash",
            _lean_flagged('def bad : String := "https://example.com -- not a comment" ++ sorry\n'),
        )
    )
    cases.append(
        (
            "reject_lean_sorry_after_quote_char_literal",
            _lean_flagged("def c : Char := '\\\"'\ndef bad : False := sorry\n"),
        )
    )
    cases.append(
        (
            "reject_lean_hole_after_primed_ident",
            _lean_flagged(
                "theorem foo (s s' : Nat) : s = s := rfl\ntheorem evil : False := sorry\n"
            ),
        )
    )

    # 5-10. Lean trust-bypass keywords
    cases.append(("reject_lean_axiom_decl", _lean_flagged("axiom fake : False\n")))
    cases.append(("reject_lean_unsafe_def", _lean_flagged("unsafe def bad : Nat := 0\n")))
    cases.append(("reject_lean_opaque_def", _lean_flagged("opaque hidden : Nat\n")))
    cases.append(("reject_lean_partial_def", _lean_flagged("partial def loop : Nat := loop\n")))
    cases.append(
        ("reject_lean_extern_attr", _lean_flagged('@[extern "c_bad"] def ext : Nat := 0\n'))
    )
    cases.append(
        ("reject_lean_csimp_attr", _lean_flagged("@[csimp] theorem fake_eq : 1 = 1 := rfl\n"))
    )

    # 11-12. Python AST eval after string literal + benign string non-false-positive
    _, py_hits = scan_python_ast_and_loc('x = "eval(1)"\ny = eval("1 + 1")\n')
    cases.append(("reject_python_ast_eval_after_string_literal", len(py_hits) >= 1))
    _, clean_hits = scan_python_ast_and_loc(
        'import re\nmsg = "never call eval(x) or os.system(y)"\npat = re.compile("abc")\n'
    )
    cases.append(("accept_benign_python_string_and_re_compile", len(clean_hits) == 0))

    # 13-20. Python AST bypasses
    _, h13 = scan_python_ast_and_loc('f = eval\nf("1 + 1")\n')
    cases.append(("reject_python_bare_eval_alias", len(h13) >= 1))
    _, h14 = scan_python_ast_and_loc('code = compile("1+1", "<x>", "eval")\n')
    cases.append(("reject_python_compile_builtin", len(h14) >= 1))
    _, h15 = scan_python_ast_and_loc('import importlib\nimportlib.import_module("os")\n')
    cases.append(("reject_python_importlib_import", len(h15) >= 1))
    _, h16a = scan_python_ast_and_loc("import pickle\n")
    _, h16b = scan_python_ast_and_loc("import marshal\n")
    cases.append(("reject_python_pickle_and_marshal", len(h16a) >= 1 and len(h16b) >= 1))
    _, h17 = scan_python_ast_and_loc("import ctypes\n")
    cases.append(("reject_python_ctypes_import", len(h17) >= 1))
    _, h18a = scan_python_ast_and_loc('import os as o\no.system("echo hi")\n')
    _, h18b = scan_python_ast_and_loc('from os import system as run_cmd\nrun_cmd("echo hi")\n')
    cases.append(("reject_python_aliased_os_system", len(h18a) >= 1 and len(h18b) >= 1))
    _, h19 = scan_python_ast_and_loc('import builtins as b\ngetattr(b, "eval")("1")\n')
    cases.append(("reject_python_getattr_dangerous", len(h19) >= 1))
    _, h20a = scan_python_ast_and_loc('import subprocess\nsubprocess.run("echo", shell=1)\n')
    _, h20b = scan_python_ast_and_loc(
        'import subprocess\nflag = True\nsubprocess.run("echo", shell=flag)\n'
    )
    cases.append(("reject_python_shell_truthy_or_var", len(h20a) >= 1 and len(h20b) >= 1))

    all_ok = all(ok for _, ok in cases)
    return {
        "ok": all_ok,
        "anti_goodhart_vendor_excluded": True,
        "total_cases": len(cases),
        "passed_cases": sum(1 for _, ok in cases if ok),
        "cases": [{"name": name, "passed": ok} for name, ok in cases],
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="SkillCert-Frontier Anti-Goodhart Dual-TCB Auditor")
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("boundary", help="Scan project Dual-TCB boundary")
    b.add_argument("--repo", default=".", help="Repository root")
    b.add_argument("--max-tier1-ratio", type=float, default=0.015)
    b.add_argument("--self-test", action="store_true")
    b.add_argument("--write", default="", help="Optional output JSON path")
    b.add_argument("--pretty", action="store_true")

    st = sub.add_parser("self-test", help="Run hard-negative scanner self-tests")
    st.add_argument("--pretty", action="store_true")

    args = ap.parse_args(argv)
    if args.cmd == "self-test":
        res = run_hard_negative_self_tests()
        print(json.dumps(res, indent=2 if args.pretty else None))
        return 0 if res["ok"] else 2

    rep = scan_trust_boundary(Path(args.repo), max_tier1_ratio=args.max_tier1_ratio)
    if args.self_test:
        st_res = run_hard_negative_self_tests()
        rep["self_test"] = st_res
        rep["ok"] = bool(rep["passed"]) and bool(st_res["ok"])
        rep["passed"] = rep["ok"]

    text = json.dumps(rep, indent=2 if args.pretty else None) + "\n"
    if args.write:
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0 if rep["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
