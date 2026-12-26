# SkillCert-Frontier: Machine-Checked Pure-Init Lean 4.37.0 Verification of Anytime-Valid, Resubmission-Proof, and Verifiable Admission for Agent Skill Registries

**Author:** Jordan D. Endres (Independent Researcher, Madison, WI; ORCID `0009-0007-1081-324X`; https://jordanendres.com)  
**AI Assistance:** Gemini 4 Neon (XHigh) — all Lean 4.37.0 proofs, axiom pins, negative controls, exact rational parity checks, and audits were independently machine-checked.  
**Non-Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by Sai Praveen Chettupalli, Narahara C. Dingari, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.  
**Target Paper:** Sai Praveen Chettupalli & Narahara C. Dingari, *"Certifying That an Agent Skill Helps: Anytime-Valid, Resubmission-Proof and Verifiable Admission for Skill Registries"* (`arXiv:2611.40028`, 2026-11-29).  
**Shared Proof Canon:** Verbatim vendored `ConstellationCore v1.8.0` (Zenodo Version DOI `10.5281/zenodo.25642332`, Concept DOI `10.5281/zenodo.25448872`, SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`).

---

## Abstract

Agent skill registries decide which candidate skills to admit by sequentially evaluating an agent with and without each skill across many candidates while allowing authors to revise and resubmit. Chettupalli & Dingari (`arXiv:2611.40028`) design an admission gate combining paired betting tests with futility stopping, online e-LOND false-discovery control with lineage alpha-spending, an information-theoretic characterization of the sample-complexity price of resubmission-proofness (with minimax, learned Laplace-smoothed, and level-tuned geometric grid constructions), and commit-reveal dual-arm credentials.

We present **SkillCert-Frontier**, a self-contained, zero-Mathlib Pure-`Init` Lean `4.37.0` formalization and exact rational (`fractions.Fraction` + `hashlib.sha256`) differential verification suite for the core statistical, information-theoretic, and protocol guarantees of Chettupalli & Dingari (`arXiv:2611.40028`). Across **19 positive Lean modules** (18 project-owned + 1 verbatim vendored `ConstellationCoreSingle.lean` v1.8.0 across 8 of its 13 pillars: `RatQ`, `LinAlg`, `CertComb`, `Protocol`, `CryptoPrim`, `WireJson`, `BugCert`, `RatInterval`; 55 canon references, `0` duplicate candidates) plus **8 negative controls** (**27 `.lean` files total**), `SkillCert-Frontier` proves **170** audited project-owned public theorems (**33** zero-axiom `[]`, **137** `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`). Information-theoretic logarithm theorems are proved over a satisfiable abstract ordered real carrier `OrderedRealCarrier V` + `LogLaw V C` (mathematically inhabited by `(ℝ, Real.log)`, avoiding the irrationality obstruction of a `ℚ`-valued logarithm), while the top-level five-pillar compositional crown theorem (`skillcert_five_pillar_crown`) is 100% carrier-free and explicitly instantiated by a constructive inhabitation witness (`skillcert_five_pillar_crown_inhabited_witness`). We pair positive proofs with **8/8** constructive `BugCert` separation disproofs (`W1`–`W8`), **8/8** kernel-refuted lowercase negative controls (`lean/neg/neg_01..08.lean`), **111** Palomar `#guard_msgs` domain pins replayed across 5 independent kernels, **144/144** exact rational and SHA-256 golden vectors verified with `0.0` drift (`369` scalar checks, `r = 1.0`), a strictly read-only Channel-1 Connectome audit (`5/5` scenarios, `0` false admissions, `0` writes, `0 B` GPU), and an Anti-Goodhart Dual-TCB Tier-1 boundary of **0.5684%** (`39 / 6,861` project-owned LOC ex-vendor; exact `0`-LOC delta against `rc trust-audit boundary`).

---

## 1. Introduction and Scope of Formalization

Evaluating whether a candidate agent skill genuinely raises task pass rates poses three simultaneous statistical and adversarial threats [Chettupalli & Dingari, 2026]:

1. **Optional stopping (`R1`)**: Repeatedly peeking at fixed-sample $t$-tests or confidence intervals inflates false admission rates far above nominal `alpha`. Safe anytime-valid inference (SAVI) addresses this via test supermartingales and betting wealth processes grounded in Ville's inequality [Ville, 1939; Ramdas et al., 2023; Waudby-Smith & Ramdas, 2024; Grünwald et al., 2024].
2. **Library multiplicity and online arrival (`R2`)**: Testing many candidate skills sequentially requires false discovery rate (FDR) control under arbitrary dependence. While e-BH controls FDR over batch e-values [Wang & Ramdas, 2022], Chettupalli & Dingari observe in Remark 2 that stopping each exam at `1 / alpha` collapses e-BH to zero admissions unless a large fraction of the window crosses; online e-LOND resolves this by fixing predictable levels at exam start [Xu & Ramdas, 2024].
3. **Adaptive resubmission and verifiability (`R3`, `R4`)**: An author who resubmits useless variants defeats per-exam validity unless the registry spends `alpha` across each skill's lineage [Tian & Ramdas, 2021; Howard et al., 2021], commits to hidden-variant seeds before beacon publication, consumes lineage and e-LOND indices irrevocably on commit, and issues recomputable dual-arm credentials.

`SkillCert-Frontier` organizes the four requirements (`R1`–`R4`) and Section 5 sample-complexity theory of Chettupalli & Dingari (`arXiv:2611.40028`) into five formalization pillars in constructive Pure-`Init` Lean `4.37.0` without Mathlib, floating-point approximations, or classical choice axioms (`Classical.choice` / `Quot.sound`).

### Formalized vs. Out-of-Scope Coverage (`arXiv:2611.40028`)

| Target Result / Mechanism | Formalized in `SkillCert-Frontier` | Explicitly Out of Scope (Not Mechanized) |
| --- | --- | --- |
| **Prop. 1 & Sec. 4.2** (Paired betting, Ville, futility) | Paired score transform, one-sided admissible bets, exact finite-horizon discrete supermartingale, optional stopping `E[K_tau] <= K_0`, discrete Ville `Pr(admit) <= alpha`, leaf-veto futility monotonicity, stale-baseline counterexample | Infinite-horizon continuous filtrations; Eq. (3) PrPl / aGRAPA empirical-variance plug-in bet estimators |
| **Remark 2** (Stopped e-BH collapse) | Exact overshoot ceiling `alpha * K_tau < 1 + lam_bar * (1 - m_0)`, universal ceiling `alpha * m_0 * K_tau < 1`, e-BH `0`-admission collapse below `m / (1 + lam_bar * (1 - m_0))`, exact `delta = 0` thresholds (`80%`, `73%`, `67%`, `50%`) | Empirical registry simulations (Sec. 6) |
| **Props. 3 & 5, Sec. 4.3, App. E** (Lineage spending & e-LOND) | Finite-sum lineage spending `sum a_k <= alpha`, product-to-sum bound, 20-retry blowup tightness (`> 42%`, `> 64%`), simultaneous `min(alpha_t, alpha * gamma_k^lin)` cap, App. E one-line e-LOND FDR step/sum, predictability invariance | Infinite-series convergence over countable lineages |
| **Prop. 6 & Thm. 7** (Price of resubmission-proofness) | Constructive `RatInterval` log/KL brackets, carrier-free `GibbsKLNonnegSpec` on `klTangentLo`, `OrderedRealCarrier V` + `LogLaw V C` Gibbs inequality, `H(pi, q) = H(pi) + KL(pi || q)`, Thm. 7(a)/(b) & Eq. (4) interval sandwich (taking Prop. 6 per-attempt bounds as hypotheses) | Prop. 6 change-of-measure / Honda–Takemura bounded-support duality proof |
| **Cor. 8 & Prop. 9** (Divergence, minimax schedules, redundancy-capacity) | Prop. 9(d) pigeonhole minimum weight `q_k <= 1/N` (`prop9d_exists_weight_le_inv_n`), Oresme harmonic divergence `H_{2^m} >= 1 + m/2` (`harmonic_dyadic_divergence`, ruling out `1/k`-tail schedules), uniform & harmonic minimax KL bounds, Prop. 9(c) redundancy-capacity easy half | Full Cor. 8 `sum 1/(k log k)` divergence and Elias–Rissanen universal schedule; minimax converse |
| **Thm. 10** (Learned Laplace-smoothed schedule) | Thm. 10(a) exact normalization `= 1`, floor `>= eps / N`, adversarial-count-proof lineage validity; Thm. 10(b) pathwise ceiling `KL(pi || q_hat) <= log(N / eps) - H(pi) <= log(N / eps)` and poisoned-count dominance | Thm. 10(c) cumulative regret and Xie–Barron minimax redundancy converse |
| **Thm. 11** (Level-tuned geometric grid) | `rho = L / (L + 1) in (0, 1)`, strict bet admissibility `0 < lam_j < 1/m_0`, `1 - rho` factor floor, Thm. 11(a) mixture supermartingale preservation, Thm. 11(b) component dominance and grid resolution bracket `rho * lam* <= lam_j <= lam*` | Thm. 11(b)–(c) asymptotic stopping-time / power-one optimality proofs |
| **Sec. 4.1, 4.4 & Alg. 1** (Commit-reveal dual-arm credentials) | `Protocol.TransSys` reachability invariant, `EpochMono` anti-abort non-rollback of `elondIndex`/`lineageAttempt`/`admittedCount`, Alg. 1 steps 2–4 log order + SHA-256 digest binding via deterministic byte concatenation | Full RFC 8785 JCS canonicalization, RFC 6962 Merkle inclusion proofs, and Ed25519 signature verification |

---

## 2. Five-Pillar Pure-Init Lean 4.37.0 Architecture

### 2.1 Pillar 1: Paired-Arm Betting Wealth, Discrete Ville Inequality, and Futility (Prop. 1, Sec. 4.2)

Given paired pass-rate differences `D_i` in `[-1, 1]` and margin `delta` in `(-1, 1)` (generalizing Eq. (2)'s `delta >= 0`), we formalize `scoreX d = (d + 1) / 2`, `nullM0 delta = (1 + delta) / 2`, **one-sided** admissible betting fractions `0 <= lam <= 1 / m_0` for the composite null `H_0: E[X_i | F_{i-1}] <= m_0` (specializing Waudby-Smith & Ramdas (2024)'s two-sided betting interval `(-1 / (1 - m_0), 1 / m_0)` to nonnegative one-sided wealth factors), and multiplicative wealth `betFactor lam x m_0 = 1 + lam * (x - m_0)` [Waudby-Smith & Ramdas, 2024]. Rather than assuming measure-theoretic abstractions that require classical choice, we encode arbitrary finite-horizon adaptive stopping rules, predictable bets, conditional distributions, and futility masks directly as an inductive filtration tree `BettingTree` (`lean/SkillCert/Spec/BettingMartingale.lean`).

Key theorems in `lean/SkillCert/Proofs/BettingMartingale.lean` (`16` public theorems):
- `paired_score_transform_sound`: establishes `PairedScoreSpec` (`X in [0, 1]`, `m_0 in (0, 1)`).
- `betFactor_nonneg` & `wealthPath_nonneg`: proves `1 + lam * (X - m_0) >= 0` and `K_n >= 0` for all admissible bets.
- `one_step_supermartingale_sound`: proves exact rational conditional expectation contraction `E[K_{n+1} | F_n] <= K_n` whenever `E[X_i | F_{i-1}] <= m_0`.
- `prop1_optional_stopping_exp_le_root` & `prop1_optional_stopping_evalue`: proves `0 <= E[K_tau] <= K_0` (and `E[K_tau] <= 1` at `K_0 = 1`) for every valid finite-horizon adaptive stopping tree.
- `prop1_discrete_ville_inequality` & `prop1_ville_unit_wealth`: proves exact finite-horizon Ville's inequality [Ville, 1939]: `Pr(admit) <= alpha * E[K_tau] <= alpha` for `K_0 = 1` over arbitrary early-stopped filtration trees.
- `prop1_futility_monotonicity` & `prop1_futility_preserves_ville`: proves leaf-veto monotonicity (`Pr(admit_with_futility) <= Pr(admit) <= alpha`, complementing arbitrary early-stopped filtration trees already covered by `prop1_ville_unit_wealth`).
- `stale_baseline_breaks_supermartingale` & `stale_baseline_witness_exceeds_threshold`: constructively demonstrates that any positive stale-comparator drift `drift > 0` strictly breaks the supermartingale property (`K * (1 + lam * drift) > K`), with a 5-step witness reaching wealth `32 >= 20` on a useless skill.

### 2.2 Pillar 2: Remark 2 Impossibility — Stopped e-BH Collapse

In `lean/SkillCert/Proofs/StoppedEBH.lean` (`13` public theorems), we formalize Remark 2 of Chettupalli & Dingari (`arXiv:2611.40028`) and its interaction with e-BH [Wang & Ramdas, 2022]:
- `remark2_stopped_wealth_strict_ceiling`: proves that stopping at the first `n` with `K_n >= 1 / alpha` under `lam_tau <= lam_bar` forces `alpha * K_tau < 1 + lam_bar * (1 - m_0)` and `K_tau < (1 + lam_bar * (1 - m_0)) / alpha`.
- `remark2_universal_cap_ceiling`: proves the universal admissible boundary `alpha * m_0 * K_tau < 1` even at `lam_bar = 1 / m_0`.
- `remark2_stopped_ebh_collapse` & `remark2_ebh_admits_zero_when_crossings_le_bound`: proves that e-BH at level `alpha` over `m` stopped exams admits strictly **`0`** skills unless strictly more than `m / (1 + lam_bar * (1 - m_0))` exams crossed `1 / alpha`.
- Exact `delta = 0` (`m_0 = 1/2`) numerical specializations: `remark2_prpl_half_80pct` (`5/4` factor, `> 80%`), `remark2_prpl_3quarter_73pct` (`11/8` factor, `> 72.73%`), `remark2_agrapa_half_67pct` (`3/2` factor, `> 66.67%`), `remark2_universal_50pct` (`2` factor, `> 50%`), and `remark2_concrete_m20_16crossed_admits_zero` (16/20 crossings at wealth `24 < 25` yield `ebhAdmitCount = 0`).

### 2.3 Pillar 3: Lineage Alpha-Spending and Online e-LOND (Props. 3, 5, Sec. 4.3)

In `lean/SkillCert/Proofs/LineageELond.lean` (`13` public theorems), we certify lineage spending [Tian & Ramdas, 2021] and online e-LOND [Xu & Ramdas, 2024]:
- `prop3_lineage_spending_sum_le_alpha` & `prop5a_product_le_sum`: proves `1 - prod_{k=1}^n (1 - a_k) <= sum_{k=1}^n a_k <= alpha` for any nonnegative schedule summing `<= 1`.
- `prop5b_const_resub_strict_mono` & `prop5b_tightness_20_retries_exceeds_alpha`: proves constant per-exam size `sigma` fails monotonically with retries, certifying the exact rational witnesses `1 - (973/1000)^20 > 42/100 > 1/20` (matching the 42.4% E3 simulation) and `1 - (19/20)^20 > 64/100 > 1/20`.
- `prop3_deployed_level_both_caps`: proves `deployedLevel = min(alpha_t, alpha * gamma_k^lin)` simultaneously respects both the e-LOND library level and the per-lineage spending cap.
- `elond_fdr_one_line_step` & `elond_fdr_sum_bound`: formalizes the Appendix E one-line e-LOND proof `1{admit_t} / R <= alpha * gamma_t * e_t` and finite-sum `FDR <= alpha`.
- `elond_predictable_level_invariant_to_future` & `elond_level_mono_admissions`: proves strict bit-for-bit invariance of `predictableElondLevel` to future exam outcomes and monotonicity under window-delayed admission counts.

### 2.4 Pillar 4: Information-Theoretic Price of Resubmission-Proofness (Thm. 7, Prop. 9, Thms. 10–11, Oresme Divergence)

Building on the classical change-of-measure, bounded-support duality, and minimax redundancy foundations [Honda & Takemura, 2010; Kaufmann et al., 2016; Xie & Barron, 1997], `lean/SkillCert/Proofs/ResubmissionPrice.lean` (`37` public theorems + `1` Spec theorem) mechanizes Section 5 cleanly in two layers using `ConstellationCore.RatInterval` and `ConstellationCore.Protocol`:

1. **100% Carrier-Free Constructive `RatQ` / `QInterval` Layer (Zero `LogLaw` Assumption):**
   - `ratLogQInterval u = [1 - 1/u, u - 1]` linked to `Protocol.logLowerNonneg` and `Protocol.padeLogNonneg` (`ratLogLo_eqv_protocol_logLower`, `ratLogPadeGeOne`), `klTangentLo_gibbs_nonneg` (certifying Tier-1 `GibbsKLNonnegSpec` constructively without any logarithm carrier), `klTangentHi_eqv_chiSq` (bridging directly to `Protocol.chiSqFin`), `kl_tangent_lo_zero_axiom_witness` (0-axiom `[]` witness), `kl_tangent_ratq_constructive_witness` (`klTangentHi = chiSqFin = 1/3`), and `thm7_rat_price_enclosure` / `thm7_price_interval_width_and_pad` (Tier-1 `ResubmissionPriceSpec` enclosure on `thm7PriceQInterval`).
   - `prop9d_exists_weight_le_inv_n` (Proposition 9(d) constructive pigeonhole minimum weight `q_k <= 1/N`) and `harmonic_dyadic_divergence` (Oresme harmonic divergence lower bound `H_{2^m} >= 1 + m/2`, ruling out `1/k`-tail schedules).
   - `prop9_uniform_sum_one`, `prop9_harmonic_sum_one`, `prop9_harmonic_strict_decreasing`, `thm10_learned_sched_ge_floor` (`q_hat_k >= eps / N > 0`), `thm10_learned_sched_sum_one` (`sum q_hat_k = 1` identically for any adversarial counts), `thm10a_adversarial_counts_lineage_valid`, `thm10b_poisoned_counts_dominance`, `thm11_gridRho_in_unit_open`, `thm11_gridLam_strictly_admissible`, `thm11a_grid_factor_pos_floor`, `thm11a_mixture_preserves_supermartingale`, `thm11b_mixture_dominates_component`, and `thm11b_grid_resolution_bracket`.
2. **Satisfiable Abstract Real-Carrier Logarithm Layer (`OrderedRealCarrier V` + `LogLaw V C`):**
   - Because any tangent-sound multiplicative logarithm on `RatQ` forces `log(2) = ln(2) notin Q`, `LogLaw V C` lands in an abstract non-degenerate ordered commutative ring carrier `OrderedRealCarrier V` receiving an order-preserving embedding `ofRatQ : RatQ -> V` (mathematically inhabited by `(V := R, fn := Real.log)` while remaining Pure-`Init` with zero `Classical.choice` / `Quot.sound`).
   - Proves `logLaw_in_ratLogQInterval`, `logLaw_one_eqv_zero`, `klLog_in_tangent_bracket`, `gibbs_kl_nonneg`, `klLog_mem_klTangentQInterval`, `crossEntropy_eqv_entropy_add_kl`, `entropyLog_nonneg`, `thm7a_lower_bound`, `thm7b_upper_bound`, `thm7_eq4_interval_sandwich` (taking Prop. 6 per-attempt bounds as hypotheses), `prop9_uniform_kl_le_logN`, `prop9c_redundancy_capacity_lower`, `prop9d_harmonic_nonincreasing_kl_le_logH`, and `thm10b_pathwise_kl_ceiling` proving BOTH `KL(pi || q_hat) <= log(N / eps) - H(pi)` AND `KL(pi || q_hat) <= log(N / eps)`.

### 2.5 Pillar 5: Commit-Reveal Dual-Arm Credentials, Carrier-Free Crown & 8/8 Adversarial BugCert Disproofs

`lean/SkillCert/Proofs/CommitReveal.lean` (`11` public theorems) instantiates `ConstellationCore.Protocol.TransSys` and `ConstellationCore.CryptoPrim.sha256Bytes` to prove `commit_reveal_invariant_reachable`, `elond_index_no_rollback`, `lineage_attempt_no_rollback`, `abort_preserves_consumed_indices`, `verifyCredentialCheck_sound`, `commit_reveal_nist_anchor_sound`, and `dual_arm_tamper_detected`. Here `computeCommitDigest` and `computeSeedDigest` use deterministic byte concatenation modeling Algorithm 1 steps 2–4 (strict log-height ordering and SHA-256 commitment, seed, and dual-arm transcript binding), rather than full JCS canonicalization, RFC 6962 Merkle proofs, or Ed25519 signatures.

In `lean/SkillCert/Proofs/Compositional.lean` (`8` public theorems), `skillcert_five_pillar_crown` combines all five pillars with **zero `LogLaw` hypothesis**, and `skillcert_five_pillar_crown_inhabited_witness` instantiates every single hypothesis of the crown theorem on explicit finite inputs (`N = 2`, `alpha = 1/20`, `eps = 1/10`, `m_0 = 1/2`, `L = 5`, `counts = (3, 1)`, `pi = (1/2, 1/2)`), machine-proving non-vacuity.

`lean/SkillCert/BugInjection/AdmissionFailureDisproofs.lean` (`12` public theorems, all `0` axioms `[]`) pairs **8 constructive `BugCert` separation theorems (`W1`–`W8`)** with **8 kernel-refuted lowercase negative controls (`lean/neg/neg_01..08.lean`)**:

| Slot | Adversarial Failure Mode | Clean Guard Verdict | Buggy Variant Refutation | Negative Control (`rc = 1`) |
| --- | --- | --- | --- | --- |
| `W1` | Stale baseline comparator (`K_5 = 32 >= 20`) | Concurrent paired `K_5 = 1 < 20` | `bug_w1_stale_baseline_disproof` | `neg_01_stale_baseline_claimed_safe.lean` |
| `W2` | Un-spent 20-retry resubmission (`> 42% > 5%`) | Lineage spend `<= 0.05` | `bug_w2_unspent_resubmission_disproof` | `neg_02_unspent_resubmission_claimed_safe.lean` |
| `W3` | Stopped-at-`1/alpha` e-BH collapse (`16/20 -> 0`) | Predicts `ebhAdmitCount = 0` | `bug_w3_stopped_ebh_collapse_disproof` | `neg_03_stopped_ebh_admits_claimed_safe.lean` |
| `W4` | Inadmissible bet `lam = 3 > 1/m_0 = 2` (`K = -1/2`) | Rejects `lam > 1/m_0` | `bug_w4_inadmissible_bet_disproof` | `neg_04_inadmissible_bet_claimed_safe.lean` |
| `W5` | Overspent schedule `[1/2, 1/2, 1/4]` (`sum = 5/4`) | `checkLineageSchedule` guard | `bug_w5_overspent_schedule_disproof` | `neg_05_overspent_schedule_claimed_safe.lean` |
| `W6` | Post-beacon commit cheat (`b_1 = 35 >= b_2 = 30`) | `Protocol.obsSys` safe | `bug_w6_protocol_obsSys_separation` | `neg_06_post_reveal_commit_claimed_safe.lean` |
| `W7` | Abort-without-index-consumption rollback | `Protocol.obsSys` safe | `bug_w7_protocol_obsSys_separation` | `neg_07_abort_reset_index_claimed_safe.lean` |
| `W8` | Non-predictable e-LOND peeking (`R_t` vs `R_{t-1}`) | `deployedLevel = min(...)` | `bug_w8_nonpredictable_elond_peek_disproof` | `neg_08_nonpredictable_elond_peek_claimed_safe.lean` |

---

## 3. Exact Rational Differential Parity, Dual-TCB, and Audits

- **Exact 144/144 Golden-Vector Parity (`0.0` drift):** `lake exe emit_golden_vectors` emits 144 exact rational `[num, den]` and SHA-256 hex vectors across 18 categories (`artifacts/golden_vectors.json`), matched 1:1 across 369 scalar checks by `comparator/verify_parity.py` (`python/skill_cert.py` using stdlib `fractions.Fraction` + `hashlib.sha256`, `r = 1.0`, `0.0` drift).
- **Anti-Goodhart Dual-TCB (`0.5684%` Tier-1):** `lean/SkillCert/Spec/SecuritySpec.lean` is `39` code LOC out of `6,861` project-owned LOC (`0.5684% <= 1.50%`, with vendored `ConstellationCoreSingle.lean` `5,169` LOC strictly excluded from the Tier-1 denominator; full-repo inclusive `39 / 12,030 = 0.3242%`, exact `0`-LOC delta vs. `rc trust-audit boundary` on Lean `10,037` and Python `1,993`). All `20/20` hard-negative scanner self-tests pass.
- **Reuse & Mutant Audits:** `rc trust-audit reuse-audit --require-core-pin --strict` reports `PIN_VERIFIED`, `55` canon references across `8/13` pillars, `0` duplicate candidates; `rc trust-audit mutant-audit --strict` reports `0` vacuities, `0` sorry/admit, `111` `#guard_msgs` pins, `8` negative controls.
- **Channel-1 Read-Only Audit:** `scripts/channel1_connectome_audit.py` passes `5/5` skill-registry scenarios strictly read-only (`?mode=ro`, `0` dynamically computed false admissions, `null_tree` tested directly at `alpha = 1/20` with `1/32 <= 1/20`, `0` external writes, `0 B` GPU).

---

## References

1. **Chettupalli, S. P., & Dingari, N. C. (2026).** Certifying That an Agent Skill Helps: Anytime-Valid, Resubmission-Proof and Verifiable Admission for Skill Registries. *arXiv preprint* `arXiv:2611.40028` (2026-11-29). https://arxiv.org/abs/2611.40028
2. **Ville, J. (1939).** *Étude critique de la notion de collectif.* Monographies des probabilités, Vol. 3, Gauthier-Villars, Paris.
3. **Waudby-Smith, I., & Ramdas, A. (2024).** Estimating means of bounded random variables by betting. *Journal of the Royal Statistical Society Series B: Statistical Methodology*, 86(1), 1–49. DOI: `10.1093/jrsssb/qkad009` (`arXiv:2010.09686`).
4. **Ramdas, A., Grünwald, P., Vovk, V., & Shafer, G. (2023).** Game-Theoretic Statistics and Safe Anytime-Valid Inference. *Statistical Science*, 38(4), 576–601. DOI: `10.1214/23-sts894` (`arXiv:2210.01948`).
5. **Grünwald, P., de Heide, R., & Koolen, W. M. (2024).** Safe testing. *Journal of the Royal Statistical Society Series B: Statistical Methodology*, 86(5), 1091–1128. DOI: `10.1093/jrsssb/qkae011` (`arXiv:1906.07801`).
6. **Wang, R., & Ramdas, A. (2022).** False discovery rate control with e-values. *Journal of the Royal Statistical Society Series B: Statistical Methodology*, 84(3), 822–852. DOI: `10.1111/rssb.12489` (`arXiv:2009.02824`).
7. **Xu, Z., & Ramdas, A. (2024).** Online multiple testing with e-values. *Proceedings of the 27th International Conference on Artificial Intelligence and Statistics (AISTATS 2024)*, PMLR 238, 3997–4005 (`arXiv:2311.06412`).
8. **Howard, S. R., Ramdas, A., McAuliffe, J., & Sekhon, J. (2021).** Time-uniform, nonparametric, nonasymptotic confidence sequences. *The Annals of Statistics*, 49(2), 1055–1080. DOI: `10.1214/20-aos1991` (`arXiv:1810.08240`).
9. **Tian, J., & Ramdas, A. (2021).** Online control of the familywise error rate. *Statistical Methods in Medical Research*, 30(4), 976–993. DOI: `10.1177/0962280220983381`.
10. **Xie, Q., & Barron, A. R. (1997).** Minimax redundancy for the class of memoryless sources. *IEEE Transactions on Information Theory*, 43(2), 646–657. DOI: `10.1109/18.556120`.
11. **Kaufmann, E., Cappé, O., & Garivier, A. (2016).** On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models. *Journal of Machine Learning Research*, 17(1), 1–42 (`arXiv:1407.4443`).
12. **Honda, J., & Takemura, A. (2010).** An Asymptotically Optimal Bandit Algorithm for Bounded Support Models. *Proceedings of the 23rd Annual Conference on Learning Theory (COLT 2010)*, 67–79.
13. **Endres, J. D. (2026).** ConstellationCore v1.8.0: 13-Pillar Pure-Init Lean 4.37.0 Shared Proof Canon. Zenodo. Version DOI: `10.5281/zenodo.25642332` (Concept DOI: `10.5281/zenodo.25448872`).
