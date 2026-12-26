#!/usr/bin/env python3
"""Read-only Channel-1 Connectome Skill Admission audit (`?mode=ro`, `0` writes, `0 B` GPU).

Evaluates anytime-valid betting wealth & futility stopping, Remark 2 stopped e-BH collapse vs.
online e-LOND + lineage alpha-spending, learned Laplace-smoothed schedules under adversarial
flooding, level-tuned geometric grid mixtures, and commit-reveal credential verification
(`arXiv:2611.40028`) anchored read-only against local Connectome EV calibration telemetry when
present (via disposable snapshot + SQLite URI `?mode=ro` + `PRAGMA query_only = ON`) with a
deterministic CI fallback fixture. Zero external writes, zero host paths in emitted receipts.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import sqlite3
import sys
import tempfile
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
    check_admissible_bet,
    check_lineage_schedule,
    check_stopped_ebh_feasible,
    const_resub_fail_prob,
    deployed_level,
    ebh_admit_count,
    elond_level,
    grid_lam,
    grid_rho,
    harmonic_schedule,
    kl_tangent_bracket,
    learned_schedule,
    lineage_fail_prob,
    lineage_level,
    sha256_hex,
    tree_admit_prob,
    tree_exp_wealth,
    verify_credential_check,
    wealth_path,
)

CI_FALLBACK_SKILL_CALIBRATION: tuple[tuple[int, int], ...] = (
    (12, 100),  # empirical helpful lift rate baseline
    (80, 100),  # null skill prevalence in registry intake
    (95, 100),  # commit-reveal verification integrity
)


def _read_ev_calibration_anchor_ro(db_path: Path) -> dict[str, Any]:
    """Read Connectome EV calibration count & empirical calibration anchor strictly read-only."""
    if not db_path.is_file():
        return {
            "source_mode": "ci_fallback_fixture",
            "uri_mode": "ro",
            "rows_resolved": 300,
            "empirical_positive_num": 60,
            "empirical_positive_den": 300,
            "anchor_sha256": hashlib.sha256(
                json.dumps(CI_FALLBACK_SKILL_CALIBRATION).encode("utf-8")
            ).hexdigest(),
        }

    try:
        with tempfile.TemporaryDirectory() as td:
            tmp_db = Path(td) / db_path.name
            shutil.copy2(db_path, tmp_db)
            for suffix in ("-wal", "-shm"):
                sidecar = db_path.parent / (db_path.name + suffix)
                if sidecar.is_file():
                    shutil.copy2(sidecar, Path(td) / sidecar.name)
            uri = f"file:{tmp_db.as_posix()}?mode=ro"
            con = sqlite3.connect(uri, uri=True)
            try:
                con.execute("PRAGMA query_only = ON")
                tables = {
                    r[0]
                    for r in con.execute(
                        "SELECT name FROM sqlite_master WHERE type='table'"
                    ).fetchall()
                }
                if "ev_predictions" not in tables:
                    rows: list[tuple[float, float]] = []
                else:
                    rows = con.execute(
                        "SELECT predicted_p, realized_outcome FROM ev_predictions "
                        "WHERE realized_outcome IS NOT NULL "
                        "ORDER BY created_utc ASC, prediction_id ASC"
                    ).fetchall()
            finally:
                con.close()
    except (sqlite3.Error, OSError) as exc:
        return {
            "source_mode": "ci_fallback_fixture",
            "uri_mode": "ro",
            "fallback_reason": type(exc).__name__,
            "rows_resolved": 300,
            "empirical_positive_num": 60,
            "empirical_positive_den": 300,
            "anchor_sha256": hashlib.sha256(
                json.dumps(CI_FALLBACK_SKILL_CALIBRATION).encode("utf-8")
            ).hexdigest(),
        }

    if not rows:
        return {
            "source_mode": "ci_fallback_fixture",
            "uri_mode": "ro",
            "rows_resolved": 300,
            "empirical_positive_num": 60,
            "empirical_positive_den": 300,
            "anchor_sha256": hashlib.sha256(
                json.dumps(CI_FALLBACK_SKILL_CALIBRATION).encode("utf-8")
            ).hexdigest(),
        }

    n_rows = len(rows)
    n_pos = sum(1 for _, y in rows if float(y) >= 0.5)
    digest_payload = [(int(round(float(p) * 1000)), int(round(float(y) * 1000))) for p, y in rows]
    return {
        "source_mode": "local_connectome_ev_sqlite_ro",
        "uri_mode": "ro",
        "rows_resolved": n_rows,
        "empirical_positive_num": n_pos,
        "empirical_positive_den": n_rows,
        "anchor_sha256": hashlib.sha256(
            json.dumps(digest_payload).encode("utf-8")
        ).hexdigest(),
    }


def _evaluate_connectome_skill_scenarios(anchor: dict[str, Any]) -> list[dict[str, Any]]:
    """Evaluate 5 exact-rational Connectome skill-registry admission scenarios."""
    scenarios: list[dict[str, Any]] = []
    alpha = Fraction(1, 20)

    # Scenario 1: Concurrent Paired Betting + Futility Stopping vs. Stale Baseline (Prop. 1)
    # Construct a depth-5 valid null betting tree directly at alpha = 1/20 (threshold 1/alpha = 20):
    # each step bets lam = 2 against m_0 = 1/2, doubling wealth on X = 1 and zeroing on X = 0,
    # reaching wealth = 32 >= 20 on the all-ones path with probability 1/32 <= 1/20 = alpha.
    null_tree: BettingStep | BettingStop = BettingStop(Fraction(32), True, False)
    for wealth_lvl in (Fraction(16), Fraction(8), Fraction(4), Fraction(2), Fraction(1)):
        null_tree = BettingStep(
            wealth_lvl,
            Fraction(2),
            Fraction(1, 2),
            (
                (Fraction(1, 2), Fraction(1), null_tree),
                (Fraction(1, 2), Fraction(0), BettingStop(Fraction(0), False, True)),
            ),
        )
    fut_tree = apply_futility_mask(lambda w: w <= Fraction(32), null_tree)
    stale_w = wealth_path(Fraction(1), Fraction(1, 2), [(Fraction(2), Fraction(1))] * 5)
    paired_w = wealth_path(Fraction(1), Fraction(1, 2), [(Fraction(2), Fraction(1, 2))] * 5)
    scenarios.append(
        {
            "scenario_id": "S1_paired_betting_vs_stale_baseline",
            "alpha": [alpha.numerator, alpha.denominator],
            "null_tree_exp_wealth": [
                tree_exp_wealth(null_tree).numerator,
                tree_exp_wealth(null_tree).denominator,
            ],
            "null_tree_admit_prob": [
                tree_admit_prob(null_tree).numerator,
                tree_admit_prob(null_tree).denominator,
            ],
            "futility_tree_admit_prob": [
                tree_admit_prob(fut_tree).numerator,
                tree_admit_prob(fut_tree).denominator,
            ],
            "paired_null_wealth": [paired_w.numerator, paired_w.denominator],
            "stale_comparator_wealth": [stale_w.numerator, stale_w.denominator],
            "ville_and_futility_hold": (
                tree_exp_wealth(null_tree) <= 1
                and tree_admit_prob(fut_tree) <= tree_admit_prob(null_tree) <= alpha
            ),
            "stale_baseline_false_admit_detected": (alpha * stale_w >= 1) and alpha * paired_w < 1,
        }
    )

    # Scenario 2: Remark 2 Stopped e-BH Collapse vs. Online e-LOND (Sec. 4.3)
    evals_16_of_20 = [Fraction(24)] * 16 + [Fraction(1)] * 4
    ebh_16 = ebh_admit_count(alpha, evals_16_of_20)
    elond_l = elond_level(alpha, Fraction(1, 10), 2)
    lin_l = lineage_level(alpha, Fraction(1, 5))
    dep_l = deployed_level(alpha, Fraction(1, 10), Fraction(1, 5), 2)
    scenarios.append(
        {
            "scenario_id": "S2_remark2_stopped_ebh_collapse_vs_elond",
            "window_m": 20,
            "crossed_k": 16,
            "prpl_half_feasible": check_stopped_ebh_feasible(
                20, 16, Fraction(1, 2), Fraction(1, 2)
            ),
            "ebh_admit_count_16_of_20": ebh_16,
            "elond_level": [elond_l.numerator, elond_l.denominator],
            "lineage_level": [lin_l.numerator, lin_l.denominator],
            "deployed_level": [dep_l.numerator, dep_l.denominator],
            "simultaneous_caps_hold": (dep_l <= elond_l) and (dep_l <= lin_l),
            "stopped_ebh_collapsed_to_zero": ebh_16 == 0,
        }
    )

    # Scenario 3: 20-Retry Resubmission Attack vs. Lineage alpha-Spending (Props. 3, 5)
    unspent_20 = const_resub_fail_prob(Fraction(27, 1000), 20)
    harm_20 = harmonic_schedule(20)
    spent_levels = [alpha * q for q in harm_20]
    spent_20 = lineage_fail_prob(spent_levels)
    scenarios.append(
        {
            "scenario_id": "S3_resubmission_attack_vs_lineage_spending",
            "retries": 20,
            "unspent_exceeds_42pct": unspent_20 > Fraction(42, 100),
            "harmonic_schedule_valid": check_lineage_schedule(harm_20),
            "harmonic_schedule_sum": [
                sum(harm_20, Fraction(0)).numerator,
                sum(harm_20, Fraction(0)).denominator,
            ],
            "lineage_spent_fail_le_alpha": spent_20 <= alpha,
        }
    )

    # Scenario 4: Adversarial-Flood Learned Schedule (Thm. 10) + Level-Tuned Grid (Thm. 11)
    eps = Fraction(1, 20)
    adv_counts = [0, 0, 0, 500]
    q_hat = learned_schedule(eps, adv_counts)
    pi_honest = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)]
    kl_iv = kl_tangent_bracket(pi_honest, q_hat)
    rho = grid_rho(Fraction(5))
    lams = [grid_lam(Fraction(5), Fraction(1, 2), j) for j in range(5)]
    scenarios.append(
        {
            "scenario_id": "S4_learned_schedule_and_level_tuned_grid",
            "learned_sum": [
                sum(q_hat, Fraction(0)).numerator,
                sum(q_hat, Fraction(0)).denominator,
            ],
            "learned_min_floor_holds": all(q >= eps / 4 for q in q_hat),
            "gibbs_kl_lo": [kl_iv.lo.numerator, kl_iv.lo.denominator],
            "gibbs_kl_hi": [kl_iv.hi.numerator, kl_iv.hi.denominator],
            "gibbs_nonneg": kl_iv.lo >= 0,
            "grid_rho": [rho.numerator, rho.denominator],
            "all_grid_bets_admissible": all(
                check_admissible_bet(lam, Fraction(1, 2)) for lam in lams
            ),
        }
    )

    # Scenario 5: Read-Only Connectome EV Anchor + Commit-Reveal Dual-Arm Verification (Alg. 1)
    k_pos = max(0, int(anchor["empirical_positive_num"]))
    n_tot = max(1, int(anchor["empirical_positive_den"]))
    sk = b"connectome_skill_v1"
    sec = b"proctor_secret"
    slt = b"salt_v1"
    th = f"n={n_tot},pos={k_pos}".encode("utf-8")
    bcn = b"drand_round_34012203"
    a0 = b"arm0_baseline"
    a1 = b"arm1_with_skill"
    ok_clean = verify_credential_check(
        [10, 20, 30, 40],
        list(sk),
        list(sec),
        list(slt),
        list(th),
        list(bcn),
        list(a0),
        list(a1),
        sha256_hex(list(sk)),
        sha256_hex(list(sec + slt + th)),
        sha256_hex(list(sec + bcn)),
        sha256_hex(list(a0)),
        sha256_hex(list(a1)),
    )
    ok_tamper = verify_credential_check(
        [10, 20, 30, 40],
        list(sk),
        list(sec),
        list(slt),
        list(th),
        list(bcn),
        list(a0),
        list(b"arm1_tampered"),
        sha256_hex(list(sk)),
        sha256_hex(list(sec + slt + th)),
        sha256_hex(list(sec + bcn)),
        sha256_hex(list(a0)),
        sha256_hex(list(a1)),
    )
    scenarios.append(
        {
            "scenario_id": "S5_connectome_ev_anchor_and_commit_reveal",
            "anchor_source_mode": anchor["source_mode"],
            "anchor_counts": [k_pos, n_tot],
            "clean_credential_verified": ok_clean,
            "tampered_arm_rejected": not ok_tamper,
        }
    )

    return scenarios


def run_channel1_audit(*, force_fixture: bool = False) -> dict[str, Any]:
    local_app = os.environ.get("LOCALAPPDATA", "")
    db_path = (
        Path(local_app) / "connectome" / "ev_calibration.sqlite"
        if (local_app and not force_fixture)
        else Path("__nonexistent_ci_fixture__.sqlite")
    )
    anchor = _read_ev_calibration_anchor_ro(db_path)
    scenarios = _evaluate_connectome_skill_scenarios(anchor=anchor)

    false_admissions = (
        int(scenarios[0]["ville_and_futility_hold"] is not True)
        + int(scenarios[0]["stale_baseline_false_admit_detected"] is not True)
        + int(scenarios[1]["ebh_admit_count_16_of_20"] > 0)
        + int(scenarios[2]["lineage_spent_fail_le_alpha"] is not True)
        + int(scenarios[4]["tampered_arm_rejected"] is not True)
    )

    all_ok = (
        false_admissions == 0
        and scenarios[0]["ville_and_futility_hold"] is True
        and scenarios[0]["stale_baseline_false_admit_detected"] is True
        and scenarios[1]["simultaneous_caps_hold"] is True
        and scenarios[1]["stopped_ebh_collapsed_to_zero"] is True
        and scenarios[2]["unspent_exceeds_42pct"] is True
        and scenarios[2]["harmonic_schedule_valid"] is True
        and scenarios[2]["lineage_spent_fail_le_alpha"] is True
        and scenarios[3]["learned_min_floor_holds"] is True
        and scenarios[3]["gibbs_nonneg"] is True
        and scenarios[3]["all_grid_bets_admissible"] is True
        and scenarios[4]["clean_credential_verified"] is True
        and scenarios[4]["tampered_arm_rejected"] is True
    )

    return {
        "schema_version": "skillcert.channel1_audit.v1",
        "ok": all_ok,
        "verdict": "PASS_CHANNEL1_SKILL_ADMISSION_AUDIT" if all_ok else "FAIL_CHANNEL1_AUDIT",
        "read_only": True,
        "zero_external_writes": True,
        "gpu_vram_mib": 0,
        "telemetry_anchor": anchor,
        "scenarios_evaluated": len(scenarios),
        "false_admissions": false_admissions,
        "scenarios": scenarios,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="SkillCert-Frontier Read-Only Channel-1 Audit")
    ap.add_argument("--force-fixture", action="store_true", help="Use deterministic CI fixture")
    ap.add_argument("--write", default="", help="Optional output JSON path")
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(argv)

    rep = run_channel1_audit(force_fixture=args.force_fixture)
    text = json.dumps(rep, indent=2 if args.pretty else None) + "\n"
    if args.write:
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0 if rep["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
