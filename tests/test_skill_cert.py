"""Unit & exact rational parity tests for SkillCert-Frontier (arXiv:2611.40028)."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

from comparator.verify_parity import verify_golden_parity
from python.skill_cert import (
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
    grid_lam,
    grid_rho,
    harmonic_schedule,
    kl_tangent_bracket,
    learned_schedule,
    lineage_fail_prob,
    lineage_level,
    null_m0,
    predictable_elond_level,
    rat_log_interval,
    score_x,
    sha256_hex,
    stopped_overshoot_factor,
    tree_admit_prob,
    tree_exp_wealth,
    uniform_schedule,
    verify_credential_check,
    wealth_path,
)
from scripts.channel1_connectome_audit import run_channel1_audit

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_exact_144_golden_vectors_parity() -> None:
    rep = verify_golden_parity(REPO_ROOT / "artifacts" / "golden_vectors.json")
    assert rep["ok"] is True, rep["mismatches"]
    assert rep["total_vectors"] == 144
    assert rep["matched_vectors"] == 144
    assert rep["max_abs_drift"] == 0.0
    assert rep["pearson_r"] == 1.0
    assert rep["scalar_checks"] >= 300


def test_prop1_betting_ville_and_futility() -> None:
    assert score_x(Fraction(-1)) == 0
    assert score_x(Fraction(1)) == 1
    assert null_m0(Fraction(0)) == Fraction(1, 2)
    assert check_admissible_bet(Fraction(2), Fraction(1, 2)) is True
    assert check_admissible_bet(Fraction(3), Fraction(1, 2)) is False
    assert bet_factor(Fraction(3), Fraction(0), Fraction(1, 2)) == Fraction(-1, 2)

    tree = BettingStep(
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
    assert tree_exp_wealth(tree) == 1
    assert tree_admit_prob(tree) == Fraction(1, 4)
    fut = apply_futility_mask(lambda w: w <= Fraction(4), tree)
    assert tree_admit_prob(fut) == 0
    assert tree_admit_prob(fut) <= tree_admit_prob(tree)


def test_remark2_stopped_ebh_exact_thresholds() -> None:
    m0 = Fraction(1, 2)
    # PrPl c=1/2 -> 80%
    assert stopped_overshoot_factor(Fraction(1, 2), m0) == Fraction(5, 4)
    assert check_stopped_ebh_feasible(20, 16, Fraction(1, 2), m0) is False
    assert check_stopped_ebh_feasible(20, 17, Fraction(1, 2), m0) is True
    assert ebh_admit_count(Fraction(1, 20), [Fraction(24)] * 16 + [Fraction(1)] * 4) == 0
    # PrPl c=3/4 -> 72.73% (73%)
    assert stopped_overshoot_factor(Fraction(3, 4), m0) == Fraction(11, 8)
    assert check_stopped_ebh_feasible(100, 72, Fraction(3, 4), m0) is False
    assert check_stopped_ebh_feasible(100, 73, Fraction(3, 4), m0) is True
    # aGRAPA c=1/2 -> 66.67% (67%)
    assert stopped_overshoot_factor(Fraction(1), m0) == Fraction(3, 2)
    assert check_stopped_ebh_feasible(30, 20, Fraction(1), m0) is False
    assert check_stopped_ebh_feasible(30, 21, Fraction(1), m0) is True
    # Universal -> 50%
    assert stopped_overshoot_factor(Fraction(2), m0) == Fraction(2)
    assert check_stopped_ebh_feasible(20, 10, Fraction(2), m0) is False
    assert check_stopped_ebh_feasible(20, 11, Fraction(2), m0) is True


def test_prop3_prop5_lineage_and_elond_predictability() -> None:
    alpha = Fraction(1, 20)
    assert const_resub_fail_prob(Fraction(27, 1000), 20) > Fraction(42, 100)
    assert const_resub_fail_prob(Fraction(1, 20), 20) > Fraction(64, 100)

    harm = harmonic_schedule(20)
    assert sum(harm, Fraction(0)) == 1
    assert check_lineage_schedule(harm) is True
    assert lineage_fail_prob([alpha * q for q in harm]) <= alpha

    dep = deployed_level(alpha, Fraction(1, 4), Fraction(1, 10), 2)
    assert dep <= elond_level(alpha, Fraction(1, 4), 2)
    assert dep <= lineage_level(alpha, Fraction(1, 10))

    h1 = [True, False, True, True, True]
    h2 = [True, False, True, False, False]
    assert predictable_elond_level(alpha, Fraction(1, 4), 3, h1) == predictable_elond_level(
        alpha, Fraction(1, 4), 3, h2
    )


def test_thm7_prop9_thm10_thm11_exact_rationals() -> None:
    # Gibbs & RatInterval log bracket
    iv = rat_log_interval(Fraction(2))
    assert iv.lo == Fraction(1, 2) and iv.hi == Fraction(1)
    pi = [Fraction(3, 4), Fraction(1, 4)]
    q = [Fraction(1, 2), Fraction(1, 2)]
    kl = kl_tangent_bracket(pi, q)
    assert kl.lo == 0 and kl.hi == Fraction(1, 4)

    # Minimax uniform & harmonic
    u = uniform_schedule(5)
    h = harmonic_schedule(5)
    assert sum(u, Fraction(0)) == 1 and sum(h, Fraction(0)) == 1
    assert all(h[i] > h[i + 1] for i in range(4))

    # Theorem 10 learned schedule under adversarial counts
    eps = Fraction(1, 20)
    q_adv = learned_schedule(eps, [0, 0, 0, 9999])
    assert sum(q_adv, Fraction(0)) == 1
    assert all(qk >= eps / 4 for qk in q_adv)

    # Theorem 11 level-tuned geometric grid
    rho = grid_rho(Fraction(4))
    assert rho == Fraction(4, 5)
    for j in range(6):
        lam_j = grid_lam(Fraction(4), Fraction(1, 2), j)
        assert 0 < lam_j < Fraction(2)
        assert check_admissible_bet(lam_j, Fraction(1, 2)) is True


def test_commit_reveal_sha256_and_bugcerts() -> None:
    assert (
        sha256_hex([])
        == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    )
    assert (
        sha256_hex([0x61, 0x62, 0x63])
        == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    )
    assert verify_credential_check(
        [10, 20, 30, 40],
        [0x61],
        [0x62],
        [0x63],
        [0x64],
        [0x65],
        [0x30],
        [0x31],
        sha256_hex([0x61]),
        sha256_hex([0x62, 0x63, 0x64]),
        sha256_hex([0x62, 0x65]),
        sha256_hex([0x30]),
        sha256_hex([0x31]),
    ) is True
    assert wealth_path(Fraction(1), Fraction(1, 2), [(Fraction(2), Fraction(1))] * 5) == 32

    slots = evaluate_bugcert_slots()
    assert len(slots) == 8
    assert all(s["clean_safe"] is True and s["buggy_safe"] is False for s in slots)


def test_channel1_ro_audit_ci_fixture() -> None:
    rep = run_channel1_audit(force_fixture=True)
    assert rep["ok"] is True
    assert rep["read_only"] is True
    assert rep["zero_external_writes"] is True
    assert rep["gpu_vram_mib"] == 0
    assert rep["scenarios_evaluated"] == 5
    assert rep["false_admissions"] == 0


def test_constellation_core_v180_pin() -> None:
    pin = json.loads(
        (REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8")
    )
    assert pin["version"] == "1.8.0"
    assert pin["doi"] == "10.5281/zenodo.25642332"
    assert pin["concept_doi"] == "10.5281/zenodo.25448872"
    assert pin["sha256"] == "6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9"
    assert pin["bytes"] == 285720
    assert pin["lines"] == 6392
