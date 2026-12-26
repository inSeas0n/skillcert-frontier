"""Pure stdlib exact rational (`fractions.Fraction`) + SHA-256 reference engine for
SkillCert-Frontier: Chettupalli & Dingari (arXiv:2611.40028, Nov 29, 2026),
"Certifying That an Agent Skill Helps: Anytime-Valid, Resubmission-Proof and Verifiable
Admission for Skill Registries".

Zero external numeric dependencies, zero floating-point drift, 0 B GPU.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Sequence


@dataclass(frozen=True)
class QInterval:
    """Closed exact rational interval `[lo, hi]` with `lo <= hi`."""

    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError(f"Invalid interval: {self.lo} > {self.hi}")

    @property
    def width(self) -> Fraction:
        return self.hi - self.lo

    def contains(self, x: Fraction) -> bool:
        return self.lo <= x <= self.hi


# ---------------------------------------------------------------------------
# Pillar 1: Paired-Arm Betting Wealth, Futility & Discrete Ville (Prop. 1)
# ---------------------------------------------------------------------------


def score_x(d: Fraction) -> Fraction:
    """Rescaled paired difference `X_i = (D_i + 1) / 2`."""
    return (d + Fraction(1)) / 2


def null_m0(delta: Fraction) -> Fraction:
    """Null mean threshold `m_0 = (1 + delta) / 2`."""
    return (Fraction(1) + delta) / 2


def check_admissible_bet(lam: Fraction, m0: Fraction) -> bool:
    """Admissible bet check `0 <= lam` and `lam * m0 <= 1`."""
    return lam >= 0 and (lam * m0) <= 1


def bet_factor(lam: Fraction, x: Fraction, m0: Fraction) -> Fraction:
    """Single-step betting wealth factor `1 + lam * (x - m0)`."""
    return Fraction(1) + lam * (x - m0)


def futility_factor(lam_f: Fraction, x: Fraction, m_f: Fraction) -> Fraction:
    """Single-step downward futility factor `1 - lam_f * (x - m_f)`."""
    return Fraction(1) - lam_f * (x - m_f)


def wealth_path(
    k0: Fraction, m0: Fraction, steps: Sequence[tuple[Fraction, Fraction]]
) -> Fraction:
    """Multiplicative betting wealth `K_n = k0 * prod_i (1 + lam_i * (x_i - m0))`."""
    cur = k0
    for lam, x in steps:
        cur = cur * bet_factor(lam, x, m0)
    return cur


def futility_path(
    k0: Fraction, m_f: Fraction, steps: Sequence[tuple[Fraction, Fraction]]
) -> Fraction:
    """Multiplicative futility wealth `K^f_n = k0 * prod_i (1 - lam_f_i * (x_i - m_f))`."""
    cur = k0
    for lam_f, x in steps:
        cur = cur * futility_factor(lam_f, x, m_f)
    return cur


@dataclass(frozen=True)
class BettingStop:
    wealth: Fraction
    admit: bool
    futility: bool


@dataclass(frozen=True)
class BettingStep:
    wealth: Fraction
    lam: Fraction
    m0: Fraction
    branches: tuple[tuple[Fraction, Fraction, "BettingTree"], ...]


BettingTree = BettingStop | BettingStep


def tree_root_wealth(t: BettingTree) -> Fraction:
    return t.wealth


def tree_exp_wealth(t: BettingTree) -> Fraction:
    if isinstance(t, BettingStop):
        return t.wealth
    return sum((p * tree_exp_wealth(child) for p, _, child in t.branches), Fraction(0))


def tree_admit_prob(t: BettingTree) -> Fraction:
    if isinstance(t, BettingStop):
        return Fraction(1) if t.admit else Fraction(0)
    return sum((p * tree_admit_prob(child) for p, _, child in t.branches), Fraction(0))


def apply_futility_mask(mask: Callable[[Fraction], bool], t: BettingTree) -> BettingTree:
    if isinstance(t, BettingStop):
        if mask(t.wealth):
            return BettingStop(t.wealth, False, True)
        return t
    return BettingStep(
        t.wealth,
        t.lam,
        t.m0,
        tuple((p, x, apply_futility_mask(mask, child)) for p, x, child in t.branches),
    )


# ---------------------------------------------------------------------------
# Pillar 2: Remark 2 Impossibility (Stopped e-BH Collapse)
# ---------------------------------------------------------------------------


def stopped_overshoot_factor(lam_bar: Fraction, m0: Fraction) -> Fraction:
    """Exact one-step overshoot multiplier `1 + lam_bar * (1 - m0)`."""
    return Fraction(1) + lam_bar * (Fraction(1) - m0)


def check_stopped_ebh_feasible(m: int, k: int, lam_bar: Fraction, m0: Fraction) -> bool:
    """Remark 2 necessary crossing condition: `k * (1 + lam_bar * (1 - m0)) > m`."""
    return Fraction(m) < Fraction(k) * stopped_overshoot_factor(lam_bar, m0)


def ebh_count_clearing(m: int, k: int, alpha: Fraction, evalues: Sequence[Fraction]) -> int:
    """Count e-values clearing `alpha * k * e >= m`."""
    return sum(1 for e in evalues if Fraction(m) <= alpha * Fraction(k) * e)


def ebh_admit_count(alpha: Fraction, evalues: Sequence[Fraction]) -> int:
    """Exact e-BH discovery count `max { k <= m : #{j : alpha * k * e_j >= m} >= k }`."""
    m = len(evalues)
    for k in range(m, 0, -1):
        if ebh_count_clearing(m, k, alpha, evalues) >= k:
            return k
    return 0


# ---------------------------------------------------------------------------
# Pillar 3: Lineage alpha-Spending & Online e-LOND (Props. 3, 5)
# ---------------------------------------------------------------------------


def lineage_level(alpha: Fraction, qk: Fraction) -> Fraction:
    return alpha * qk


def elond_level(alpha: Fraction, gamma_t: Fraction, prev_admissions: int) -> Fraction:
    return alpha * gamma_t * Fraction(prev_admissions + 1)


def deployed_level(
    alpha: Fraction, gamma_t: Fraction, gamma_lin_k: Fraction, prev_admissions: int
) -> Fraction:
    return min(elond_level(alpha, gamma_t, prev_admissions), lineage_level(alpha, gamma_lin_k))


def survival_prod(levels: Sequence[Fraction]) -> Fraction:
    prod = Fraction(1)
    for a in levels:
        prod *= Fraction(1) - a
    return prod


def lineage_fail_prob(levels: Sequence[Fraction]) -> Fraction:
    return Fraction(1) - survival_prod(levels)


def const_resub_fail_prob(sigma: Fraction, retries: int) -> Fraction:
    return Fraction(1) - (Fraction(1) - sigma) ** retries


def check_lineage_schedule(qs: Sequence[Fraction]) -> bool:
    return all(q >= 0 for q in qs) and sum(qs, Fraction(0)) <= 1


def predictable_elond_level(
    alpha: Fraction, gamma_t: Fraction, t_prev: int, full_history: Sequence[bool]
) -> Fraction:
    r_prev = sum(1 for x in full_history[:t_prev] if x)
    return elond_level(alpha, gamma_t, r_prev)


# ---------------------------------------------------------------------------
# Pillar 4: Information-Theoretic Price, Minimax, Learned & Grid (Thms. 7-11)
# ---------------------------------------------------------------------------


def rat_log_interval(u: Fraction) -> QInterval:
    """Constructive exact rational log bracket `[1 - 1/u, u - 1]` for `u > 0`."""
    if u <= 0:
        raise ValueError("u must be strictly positive")
    return QInterval(Fraction(1) - Fraction(1) / u, u - Fraction(1))


def pade_log_nonneg(x: Fraction) -> Fraction:
    """`ConstellationCore.Protocol.padeLogNonneg`: `2x / (2 + x)` for `x >= 0`."""
    if x < 0:
        raise ValueError("x must be nonnegative")
    return (Fraction(2) * x) / (Fraction(2) + x)


def rat_log_pade_lo(u: Fraction) -> Fraction:
    """Tighter Padé lower bound `2(u-1)/(u+1)` for `u >= 1`, else `1 - 1/u`."""
    if u >= 1:
        return pade_log_nonneg(u - Fraction(1))
    return rat_log_interval(u).lo


def kl_tangent_bracket(pi: Sequence[Fraction], q: Sequence[Fraction]) -> QInterval:
    """Exact rational bracket `[∑(pi_i - q_i), ∑ pi_i (pi_i/q_i - 1)]` for `KL(pi || q)`."""
    lo = sum((p - qi for p, qi in zip(pi, q)), Fraction(0))
    hi = sum((p * (p / qi - Fraction(1)) for p, qi in zip(pi, q)), Fraction(0))
    return QInterval(lo, hi)


def harmonic_number(n: int) -> Fraction:
    """Exact finite harmonic number `H_n = ∑_{k=1}^n 1/k`."""
    return sum((Fraction(1, k) for k in range(1, n + 1)), Fraction(0))


def uniform_schedule(n: int) -> list[Fraction]:
    if n <= 0:
        raise ValueError("n must be positive")
    return [Fraction(1, n) for _ in range(n)]


def harmonic_schedule(n: int) -> list[Fraction]:
    if n <= 0:
        raise ValueError("n must be positive")
    h_n = harmonic_number(n)
    return [Fraction(1, k) / h_n for k in range(1, n + 1)]


def learned_schedule(eps: Fraction, counts: Sequence[int]) -> list[Fraction]:
    """Theorem 10 Laplace-smoothed schedule `q̂_k = (1 - eps)(c_k + 1)/(m + N) + eps/N`."""
    n = len(counts)
    if n <= 0:
        raise ValueError("counts must be non-empty")
    m = sum(counts)
    return [
        (Fraction(1) - eps) * Fraction(c + 1, m + n) + eps * Fraction(1, n)
        for c in counts
    ]


def grid_rho(level_nats: Fraction) -> Fraction:
    """Theorem 11 geometric grid ratio `rho = L / (L + 1)`."""
    if level_nats <= 0:
        raise ValueError("L must be positive")
    return level_nats / (level_nats + Fraction(1))


def grid_lam(level_nats: Fraction, m0: Fraction, j: int) -> Fraction:
    """Theorem 11 geometric grid bet `lam_j = rho^{j+1} / m0`."""
    rho = grid_rho(level_nats)
    return (rho ** (j + 1)) / m0


def mixture_wealth(weights: Sequence[Fraction], wealths: Sequence[Fraction]) -> Fraction:
    return sum((w * k for w, k in zip(weights, wealths)), Fraction(0))


# ---------------------------------------------------------------------------
# Pillar 5: Commit-Reveal SHA-256 Credentials & BugCert Witnesses (Alg. 1)
# ---------------------------------------------------------------------------


def sha256_hex(byte_vals: Sequence[int]) -> str:
    return hashlib.sha256(bytes(byte_vals)).hexdigest()


def verify_credential_check(
    heights: Sequence[int],
    skill_bytes: Sequence[int],
    secret_bytes: Sequence[int],
    salt_bytes: Sequence[int],
    theta_bytes: Sequence[int],
    beacon_bytes: Sequence[int],
    arm0_bytes: Sequence[int],
    arm1_bytes: Sequence[int],
    logged_skill_hex: str,
    logged_commit_hex: str,
    logged_seed_hex: str,
    logged_arm0_hex: str,
    logged_arm1_hex: str,
) -> bool:
    b0, b1, b2, b3 = heights
    commit_payload = list(secret_bytes) + list(salt_bytes) + list(theta_bytes)
    seed_payload = list(secret_bytes) + list(beacon_bytes)
    return (
        b0 < b1
        and b1 < b2
        and b2 < b3
        and sha256_hex(skill_bytes) == logged_skill_hex
        and sha256_hex(commit_payload) == logged_commit_hex
        and sha256_hex(seed_payload) == logged_seed_hex
        and sha256_hex(arm0_bytes) == logged_arm0_hex
        and sha256_hex(arm1_bytes) == logged_arm1_hex
    )


def commit_and_abort_indices(
    init_elond: int, init_lineage: int, *, refund_on_abort: bool
) -> tuple[int, int]:
    """Deterministic commit-then-abort index transition mirroring Lean `w7CleanStep`/`w7BuggyStep`.

    Commitment consumes both `(elond_index, lineage_attempt)` by +1; clean abort preserves
    consumed indices, whereas the buggy abort-refund path rolls both counters back by 1.
    """
    elond_after_commit = init_elond + 1
    lineage_after_commit = init_lineage + 1
    if refund_on_abort:
        return (elond_after_commit - 1, lineage_after_commit - 1)
    return (elond_after_commit, lineage_after_commit)


def evaluate_bugcert_slots() -> list[dict[str, object]]:
    """Evaluate all 8 BugCert clean-vs-buggy witnesses W1..W8 in exact `Fraction`."""
    # W1: stale baseline
    w1_paired = wealth_path(
        Fraction(1), Fraction(1, 2), [(Fraction(2), Fraction(1, 2))] * 5
    )
    w1_stale = wealth_path(
        Fraction(1), Fraction(1, 2), [(Fraction(2), Fraction(1))] * 5
    )
    w1_clean = Fraction(1, 20) * w1_paired < 1
    w1_buggy = Fraction(1, 20) * w1_stale < 1

    # W2: unspent resubmission (20 retries at sigma=27/1000)
    w2_sched = [Fraction(1, 20)] * 20
    w2_clean = check_lineage_schedule(w2_sched) and (
        Fraction(1, 20) * sum(w2_sched, Fraction(0)) <= Fraction(1, 20)
    )
    w2_buggy = const_resub_fail_prob(Fraction(27, 1000), 20) <= Fraction(1, 20)

    # W3: stopped e-BH collapse (16/20 crossed at 24 < 25 under PrPl c=1/2)
    w3_evals = [Fraction(24)] * 16 + [Fraction(1)] * 4
    w3_clean = ebh_admit_count(Fraction(1, 20), w3_evals) == 0
    w3_buggy = ebh_admit_count(Fraction(1, 20), w3_evals) > 0

    # W4: inadmissible bet lam=3 > 1/m0=2 on X=0
    w4_clean = (
        bet_factor(Fraction(3), Fraction(0), Fraction(1, 2)) >= 0
        if check_admissible_bet(Fraction(3), Fraction(1, 2))
        else True
    )
    w4_buggy = bet_factor(Fraction(3), Fraction(0), Fraction(1, 2)) >= 0

    # W5: overspent schedule [1/2, 1/2, 1/4]
    w5_sched = [Fraction(1, 2), Fraction(1, 2), Fraction(1, 4)]
    w5_clean = (
        Fraction(1, 20) * sum(w5_sched, Fraction(0)) <= Fraction(1, 20)
        if check_lineage_schedule(w5_sched)
        else True
    )
    w5_buggy = Fraction(1, 20) * sum(w5_sched, Fraction(0)) <= Fraction(1, 20)

    # W6: post-beacon commit cheat b1=35 >= b2=30 verified through `verify_credential_check`
    sk, sec, slt, th, bcn, a0, a1 = [1], [2], [3], [4], [5], [6], [7]
    digests = (
        sha256_hex(sk),
        sha256_hex(sec + slt + th),
        sha256_hex(sec + bcn),
        sha256_hex(a0),
        sha256_hex(a1),
    )
    w6_clean_accepts_valid = verify_credential_check(
        [10, 20, 30, 40], sk, sec, slt, th, bcn, a0, a1, *digests
    )
    w6_rejects_post_beacon = not verify_credential_check(
        [10, 35, 30, 40], sk, sec, slt, th, bcn, a0, a1, *digests
    )
    w6_clean = w6_clean_accepts_valid and w6_rejects_post_beacon
    w6_buggy = verify_credential_check(
        [10, 35, 30, 40], sk, sec, slt, th, bcn, a0, a1, *digests
    )

    # W7: abort-without-index-consumption cheat via `commit_and_abort_indices`
    e_clean, l_clean = commit_and_abort_indices(5, 2, refund_on_abort=False)
    e_buggy, l_buggy = commit_and_abort_indices(5, 2, refund_on_abort=True)
    w7_clean = (e_clean >= 6) and (l_clean >= 3)
    w7_buggy = (e_buggy >= 6) and (l_buggy >= 3)

    # W8: non-predictable e-LOND peeking
    w8_dep = deployed_level(Fraction(1, 20), Fraction(1, 10), Fraction(1, 10), 0)
    w8_clean = (
        w8_dep <= elond_level(Fraction(1, 20), Fraction(1, 10), 0)
        and w8_dep <= lineage_level(Fraction(1, 20), Fraction(1, 10))
    )
    w8_peek = elond_level(Fraction(1, 20), Fraction(1, 10), 3)
    w8_buggy = (
        w8_peek <= elond_level(Fraction(1, 20), Fraction(1, 10), 0)
        and w8_peek <= lineage_level(Fraction(1, 20), Fraction(1, 10))
    )

    specs = [
        (1, "W1_stale_baseline", w1_clean, w1_buggy),
        (2, "W2_unspent_resubmission", w2_clean, w2_buggy),
        (3, "W3_stopped_ebh_collapse", w3_clean, w3_buggy),
        (4, "W4_inadmissible_bet", w4_clean, w4_buggy),
        (5, "W5_overspent_schedule", w5_clean, w5_buggy),
        (6, "W6_post_reveal_commit", w6_clean, w6_buggy),
        (7, "W7_abort_reset_index", w7_clean, w7_buggy),
        (8, "W8_nonpredictable_elond_peek", w8_clean, w8_buggy),
    ]
    return [
        {
            "slot_id": sid,
            "id": name,
            "clean_safe": cl,
            "buggy_safe": bg,
            "separated": cl and (not bg),
        }
        for sid, name, cl, bg in specs
    ]
