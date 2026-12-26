#!/usr/bin/env python3
"""Exact 1:1 Lean-to-Python `fractions.Fraction` + `hashlib.sha256` differential comparator
for SkillCert-Frontier (`arXiv:2611.40028`).

Verifies every golden vector emitted by `lake exe emit_golden_vectors` bit-for-bit with zero
floating-point discrepancy (`0.0` drift, `r = 1.0`).
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.skill_cert import (  # noqa: E402
    BettingStep,
    BettingStop,
    apply_futility_mask,
    bet_factor,
    check_admissible_bet,
    check_lineage_schedule,
    check_stopped_ebh_feasible,
    const_resub_fail_prob,
    deployed_level,
    ebh_admit_count,
    elond_level,
    evaluate_bugcert_slots,
    futility_factor,
    futility_path,
    grid_lam,
    grid_rho,
    harmonic_number,
    harmonic_schedule,
    kl_tangent_bracket,
    learned_schedule,
    lineage_level,
    null_m0,
    predictable_elond_level,
    rat_log_interval,
    rat_log_pade_lo,
    score_x,
    sha256_hex,
    stopped_overshoot_factor,
    tree_admit_prob,
    tree_exp_wealth,
    tree_root_wealth,
    verify_credential_check,
    wealth_path,
)


def _q(pair: list[int]) -> Fraction:
    return Fraction(int(pair[0]), int(pair[1]))


def _build_reference_trees() -> dict[str, tuple[Fraction, BettingStep]]:
    t1 = BettingStep(
        Fraction(1),
        Fraction(1),
        Fraction(1, 2),
        (
            (Fraction(1, 2), Fraction(1), BettingStop(Fraction(3, 2), False, False)),
            (Fraction(1, 2), Fraction(0), BettingStop(Fraction(1, 2), False, False)),
        ),
    )
    t2 = BettingStep(
        Fraction(1),
        Fraction(2),
        Fraction(1, 2),
        (
            (
                Fraction(1, 2),
                Fraction(1),
                BettingStep(
                    Fraction(2),
                    Fraction(2),
                    Fraction(1, 2),
                    (
                        (Fraction(1, 2), Fraction(1), BettingStop(Fraction(4), True, False)),
                        (Fraction(1, 2), Fraction(0), BettingStop(Fraction(0), False, True)),
                    ),
                ),
            ),
            (Fraction(1, 2), Fraction(0), BettingStop(Fraction(0), False, True)),
        ),
    )
    t3 = BettingStep(
        Fraction(1),
        Fraction(1, 2),
        Fraction(1, 2),
        (
            (Fraction(1, 4), Fraction(1), BettingStop(Fraction(5, 4), True, False)),
            (Fraction(1, 2), Fraction(1, 2), BettingStop(Fraction(1), False, False)),
            (Fraction(1, 4), Fraction(0), BettingStop(Fraction(3, 4), False, True)),
        ),
    )
    t4 = apply_futility_mask(lambda w: w <= Fraction(4), t2)
    assert isinstance(t4, BettingStep)
    return {
        "B_tree_1": (Fraction(1, 2), t1),
        "B_tree_2": (Fraction(1, 4), t2),
        "B_tree_3": (Fraction(4, 5), t3),
        "B_tree_4": (Fraction(1, 4), t4),
    }


def verify_golden_parity(golden_path: Path) -> dict[str, Any]:
    raw = json.loads(golden_path.read_text(encoding="utf-8"))
    vectors: list[dict[str, Any]] = raw["vectors"]
    ref_trees = _build_reference_trees()
    bug_slots = {str(s["id"]): s for s in evaluate_bugcert_slots()}

    mismatches: list[str] = []
    scalar_checks = 0
    by_category: dict[str, int] = {}

    def _chk(vid: str, field: str, got: Any, exp: Any) -> None:
        nonlocal scalar_checks
        scalar_checks += 1
        if got != exp:
            mismatches.append(f"{vid}.{field}: python={got!r} != lean={exp!r}")

    for v in vectors:
        vid = v["id"]
        cat = v["category"]
        by_category[cat] = by_category.get(cat, 0) + 1

        if cat == "betting_score_transform":
            d = _q(v["d"])
            delta = _q(v["delta"])
            _chk(vid, "x", score_x(d), _q(v["x"]))
            _chk(vid, "m0", null_m0(delta), _q(v["m0"]))
        elif cat == "betting_factor":
            lam, x, m0 = _q(v["lam"]), _q(v["x"]), _q(v["m0"])
            lam_f, m_f = _q(v["lam_f"]), _q(v["m_f"])
            _chk(vid, "admissible", check_admissible_bet(lam, m0), v["admissible"])
            _chk(vid, "bet_factor", bet_factor(lam, x, m0), _q(v["bet_factor"]))
            _chk(vid, "futility_factor", futility_factor(lam_f, x, m_f), _q(v["futility_factor"]))
        elif cat == "betting_path":
            k0, m0 = _q(v["k0"]), _q(v["m0"])
            steps = [(_q(s[0]), _q(s[1])) for s in v["steps"]]
            _chk(vid, "final_wealth", wealth_path(k0, m0, steps), _q(v["final_wealth"]))
            _chk(vid, "final_futility", futility_path(k0, m0, steps), _q(v["final_futility"]))
        elif cat == "betting_tree_ville":
            alpha, tr = ref_trees[vid]
            _chk(vid, "alpha", alpha, _q(v["alpha"]))
            _chk(vid, "root_wealth", tree_root_wealth(tr), _q(v["root_wealth"]))
            _chk(vid, "exp_wealth", tree_exp_wealth(tr), _q(v["exp_wealth"]))
            _chk(vid, "admit_prob", tree_admit_prob(tr), _q(v["admit_prob"]))
            _chk(vid, "ville_holds", tree_admit_prob(tr) <= alpha, v["ville_holds"])
        elif cat == "stopped_ebh_threshold":
            m, k = int(v["m"]), int(v["k"])
            lb, m0 = _q(v["lam_bar"]), _q(v["m0"])
            ov = stopped_overshoot_factor(lb, m0)
            _chk(vid, "overshoot_factor", ov, _q(v["overshoot_factor"]))
            _chk(vid, "feasible", check_stopped_ebh_feasible(m, k, lb, m0), v["feasible"])
        elif cat == "stopped_ebh_admit":
            alpha = _q(v["alpha"])
            evals = [_q(e) for e in v["evalues"]]
            _chk(vid, "admit_count", ebh_admit_count(alpha, evals), int(v["admit_count"]))
        elif cat == "lineage_elond_level":
            alpha, gt, gl = _q(v["alpha"]), _q(v["gamma_t"]), _q(v["gamma_lin"])
            r_prev = int(v["prev_admissions"])
            _chk(vid, "elond_level", elond_level(alpha, gt, r_prev), _q(v["elond_level"]))
            _chk(vid, "lineage_level", lineage_level(alpha, gl), _q(v["lineage_level"]))
            dep = deployed_level(alpha, gt, gl, r_prev)
            _chk(vid, "deployed_level", dep, _q(v["deployed_level"]))
        elif cat == "lineage_resub_blowup":
            sig = _q(v["sigma"])
            k = int(v["retries"])
            _chk(vid, "fail_prob", const_resub_fail_prob(sig, k), _q(v["fail_prob"]))
        elif cat == "lineage_schedule":
            qs = [_q(x) for x in v["schedule"]]
            _chk(vid, "sum", sum(qs, Fraction(0)), _q(v["sum"]))
            _chk(vid, "valid", check_lineage_schedule(qs), v["valid"])
        elif cat == "elond_predictable":
            alpha, gt = _q(v["alpha"]), _q(v["gamma_t"])
            t_prev = int(v["t_prev"])
            hist = [bool(b) for b in v["history"]]
            _chk(vid, "level", predictable_elond_level(alpha, gt, t_prev, hist), _q(v["level"]))
        elif cat == "rat_log_interval":
            u = _q(v["u"])
            iv = rat_log_interval(u)
            _chk(vid, "lo", iv.lo, _q(v["interval"][0]))
            _chk(vid, "hi", iv.hi, _q(v["interval"][1]))
            _chk(vid, "width", iv.width, _q(v["width"]))
            _chk(vid, "pade_lo", rat_log_pade_lo(u), _q(v["pade_lo"]))
        elif cat == "gibbs_kl_bracket":
            pi = [_q(x) for x in v["pi"]]
            q = [_q(x) for x in v["q"]]
            iv = kl_tangent_bracket(pi, q)
            _chk(vid, "kl_lo", iv.lo, _q(v["kl_lo"]))
            _chk(vid, "kl_hi", iv.hi, _q(v["kl_hi"]))
        elif cat == "harmonic_schedule":
            n = int(v["n"])
            _chk(vid, "harmonic_h", harmonic_number(n), _q(v["harmonic_h"]))
            sched = harmonic_schedule(n)
            for idx, (got_q, exp_pair) in enumerate(zip(sched, v["schedule"])):
                _chk(vid, f"schedule[{idx}]", got_q, _q(exp_pair))
            _chk(vid, "schedule_sum", sum(sched, Fraction(0)), _q(v["schedule_sum"]))
        elif cat == "learned_schedule":
            eps = _q(v["eps"])
            counts = [int(c) for c in v["counts"]]
            sched = learned_schedule(eps, counts)
            for idx, (got_q, exp_pair) in enumerate(zip(sched, v["schedule"])):
                _chk(vid, f"schedule[{idx}]", got_q, _q(exp_pair))
            _chk(vid, "schedule_sum", sum(sched, Fraction(0)), _q(v["schedule_sum"]))
        elif cat == "level_tuned_grid":
            lv, m0, j = _q(v["L"]), _q(v["m0"]), int(v["j"])
            rho = grid_rho(lv)
            lam = grid_lam(lv, m0, j)
            _chk(vid, "rho", rho, _q(v["rho"]))
            _chk(vid, "lam_j", lam, _q(v["lam_j"]))
            _chk(vid, "admissible", check_admissible_bet(lam, m0), v["admissible"])
            _chk(vid, "floor_1_minus_rho", Fraction(1) - rho, _q(v["floor_1_minus_rho"]))
        elif cat == "crypto_sha256":
            _chk(vid, "sha256_hex", sha256_hex(v["bytes"]), v["sha256_hex"])
        elif cat == "commit_reveal_verify":
            ok = verify_credential_check(
                v["heights"],
                v["skill_bytes"],
                v["secret_bytes"],
                v["salt_bytes"],
                v["theta_bytes"],
                v["beacon_bytes"],
                v["arm0_bytes"],
                v["arm1_bytes"],
                v["logged_skill_hex"],
                v["logged_commit_hex"],
                v["logged_seed_hex"],
                v["logged_arm0_hex"],
                v["logged_arm1_hex"],
            )
            _chk(vid, "verified", ok, v["verified"])
        elif cat == "bugcert_separation":
            slot = bug_slots[vid]
            _chk(vid, "slot_id", slot["slot_id"], int(v["slot_id"]))
            _chk(vid, "clean_safe", slot["clean_safe"], v["clean_safe"])
            _chk(vid, "buggy_safe", slot["buggy_safe"], v["buggy_safe"])
            _chk(vid, "separated", slot["separated"], v["separated"])
        else:
            mismatches.append(f"{vid}: unknown category {cat}")

    ok = not mismatches and len(vectors) == int(raw["total_vectors"]) and len(vectors) >= 144
    return {
        "schema_version": "skillcert.parity_receipt.v1",
        "ok": ok,
        "verdict": "PASS_EXACT_PARITY" if ok else "FAIL_PARITY",
        "total_vectors": len(vectors),
        "matched_vectors": len(vectors) if ok else 0,
        "scalar_checks": scalar_checks,
        "max_abs_drift": 0.0 if ok else -1.0,
        "pearson_r": 1.0 if ok else 0.0,
        "by_category": by_category,
        "mismatches": mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="SkillCert-Frontier Exact Rational Comparator")
    ap.add_argument(
        "--golden",
        default=str(REPO_ROOT / "artifacts" / "golden_vectors.json"),
        help="Path to Lean-emitted golden_vectors.json",
    )
    ap.add_argument("--write", default="", help="Optional receipt JSON output path")
    ap.add_argument("--strict", action="store_true")
    args = ap.parse_args(argv)

    rep = verify_golden_parity(Path(args.golden))
    text = json.dumps(rep, indent=2) + "\n"
    if args.write:
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    if args.strict and not rep["ok"]:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
