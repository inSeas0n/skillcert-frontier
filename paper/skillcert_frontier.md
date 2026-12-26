# SkillCert-Frontier: Machine-Checked Pure-Init Lean 4.37.0 Verification of Anytime-Valid, Resubmission-Proof, and Verifiable Admission for Agent Skill Registries

**Author:** Jordan D. Endres (Independent Researcher, Madison, WI; ORCID `0009-0007-1081-324X`; https://jordanendres.com)  
**AI Assistance:** Gemini 4 Neon (XHigh) — all Lean 4.37.0 proofs, axiom pins, negative controls, exact rational parity checks, and audits were independently machine-checked.  
**Non-Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by Sai Praveen Chettupalli, Narahara C. Dingari, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.  
**Target Paper:** Sai Praveen Chettupalli & Narahara C. Dingari, *"Certifying That an Agent Skill Helps: Anytime-Valid, Resubmission-Proof and Verifiable Admission for Skill Registries"* (`arXiv:2611.40028`, 2026-11-29).  
**Shared Proof Canon:** Verbatim vendored `ConstellationCore v1.8.0` (Zenodo Version DOI `10.5281/zenodo.25642332`, Concept DOI `10.5281/zenodo.25448872`, SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`).

---

## Abstract

Agent skill registries decide which candidate skills to admit by sequentially evaluating an agent with and without each skill across many candidates while allowing authors to revise and resubmit. Chettupalli & Dingari (`arXiv:2611.40028`) design an admission gate combining paired betting tests with futility stopping, online e-LOND false-discovery control with lineage alpha-spending, an information-theoretic characterization of the sample-complexity price of resubmission-proofness (with minimax, learned Laplace-smoothed, and level-tuned geometric grid constructions), and commit-reveal dual-arm credentials.

We present **SkillCert-Frontier**, a self-contained, zero-Mathlib Pure-`Init` Lean `4.37.0` formalization and exact rational (`fractions.Fraction` + `hashlib.sha256`) differential verification suite for the core statistical, information-theoretic, and protocol guarantees of Chettupalli & Dingari (`arXiv:2611.40028`). Consuming verbatim vendored `ConstellationCore v1.8.0` across 8 of its 13 pillars (`RatQ`, `LinAlg`, `CertComb`, `Protocol`, `CryptoPrim`, `WireJson`, `BugCert`, `RatInterval`; 55 canon references, `0` duplicate candidates), `SkillCert-Frontier` proves **165** audited project-owned public theorems (**32** zero-axiom `[]`, **133** `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`). We pair these positive proofs with **8/8** constructive `BugCert` adversarial separation disproofs (`W1`–`W8`), **8/8** kernel-refuted lowercase negative controls (`lean/neg/neg_01..08.lean`), **106** Palomar `#guard_msgs` domain axiom pins replayed across independent kernels, **144/144** exact rational and SHA-256 golden vectors verified with `0.0` drift (`369` scalar checks, `r = 1.0`), a strictly read-only Channel-1 Connectome audit (`5/5` scenarios, `0` writes, `0 B` GPU), and an Anti-Goodhart Dual-TCB Tier-1 boundary of **0.6012%** (`39 / 6,487` project-owned LOC ex-vendor; exact `0`-LOC delta against `rc trust-audit boundary`).

---

## 1. Introduction and Scope of Formalization

Evaluating whether a candidate agent skill genuinely raises task pass rates poses three simultaneous statistical and adversarial threats [Chettupalli & Dingari, 2026]:

1. **Optional stopping (`R1`)**: Repeatedly peeking at fixed-sample $t$-tests or confidence intervals inflates false admission rates far above nominal `alpha`. Safe anytime-valid inference (SAVI) addresses this via test supermartingales and betting wealth processes grounded in Ville's inequality [Ville, 1939; Ramdas et al., 2023; Waudby-Smith & Ramdas, 2024; Grünwald et al., 2024].
2. **Library multiplicity and online arrival (`R2`)**: Testing many candidate skills sequentially requires false discovery rate (FDR) control under arbitrary dependence. While e-BH controls FDR over batch e-values [Wang & Ramdas, 2022], Chettupalli & Dingari observe in Remark 2 that stopping each exam at `1 / alpha` collapses e-BH to zero admissions unless a large fraction of the window crosses; online e-LOND resolves this by fixing predictable levels at exam start [Xu & Ramdas, 2024].
3. **Adaptive resubmission and verifiability (`R3`, `R4`)**: An author who resubmits useless variants defeats per-exam validity unless the registry spends `alpha` across each skill's lineage [Tian & Ramdas, 2021; Howard et al., 2021], commits to hidden-variant seeds before beacon publication, consumes lineage and e-LOND indices irrevocably on commit, and issues recomputable dual-arm credentials.

`SkillCert-Frontier` mechanizes all five pillars of Chettupalli & Dingari (`arXiv:2611.40028`) in constructive Pure-`Init` Lean `4.37.0` without Mathlib, floating-point approximations, or classical choice axioms (`Classical.choice` / `Quot.sound`).

---

## 2. Five-Pillar Pure-Init Lean 4.37.0 Architecture

### 2.1 Pillar 1: Paired-Arm Betting Wealth, Discrete Ville Inequality, and Futility (Prop. 1, Sec. 4.2)

Given paired pass-rate differences `D_i` in `[-1, 1]` and margin `delta` in `(-1, 1)`, we formalize `scoreX d = (d + 1) / 2`, `nullM0 delta = (1 + delta) / 2`, admissible bets `0 <= lam <= 1 / m_0`, and multiplicative wealth `betFactor lam x m_0 = 1 + lam * (x - m_0)` [Waudby-Smith & Ramdas, 2024]. Rather than assuming measure-theoretic abstractions that require classical choice, we encode arbitrary finite-horizon adaptive stopping rules, predictable bets, conditional distributions, and futility masks directly as an inductive filtration tree `BettingTree` (`lean/SkillCert/Spec/BettingMartingale.lean`).

Key theorems in `lean/SkillCert/Proofs/BettingMartingale.lean` (`16` public theorems):
- `paired_score_transform_sound`: establishes `PairedScoreSpec` (`X in [0, 1]`, `m_0 in (0, 1)`).
- `betFactor_nonneg` & `wealthPath_nonneg`: proves `1 + lam * (X - m_0) >= 0` and `K_n >= 0` for all admissible bets.
- `one_step_supermartingale_sound`: proves exact rational conditional expectation contraction `E[K_{n+1} | F_n] <= K_n` whenever `E[X_i | F_{i-1}] <= m_0`.
- `prop1_optional_stopping_exp_le_root` & `prop1_optional_stopping_evalue`: proves `0 <= E[K_tau] <= K_0` (and `E[K_tau] <= 1` at `K_0 = 1`) for every valid finite-horizon adaptive stopping tree.
- `prop1_discrete_ville_inequality` & `prop1_ville_unit_wealth`: proves exact finite-horizon Ville's inequality [Ville, 1939]: `Pr(admit) <= alpha * E[K_tau] <= alpha` for `K_0 = 1`.
- `prop1_futility_monotonicity` & `prop1_futility_preserves_ville`: proves adding any futility mask only reduces or preserves admission probability (`Pr(admit_with_futility) <= Pr(admit) <= alpha`).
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

### 2.4 Pillar 4: Information-Theoretic Price of Resubmission-Proofness (Thm. 7, Cor. 8, Prop. 9, Thms. 10–11)

Building on the classical change-of-measure, bounded-support duality, and minimax redundancy foundations [Honda & Takemura, 2010; Kaufmann et al., 2016; Xie & Barron, 1997], `lean/SkillCert/Proofs/ResubmissionPrice.lean` (`33` public theorems + `1` Spec theorem) mechanizes Section 5 constructively using `ConstellationCore.RatInterval` and `ConstellationCore.Protocol`:
- **Constructive Rational Log Brackets & Gibbs' Inequality**: `ratLogQInterval u = [1 - 1/u, u - 1]` (linked to `Protocol.logLowerNonneg` and `Protocol.padeLogNonneg` via `ratLogLo_eqv_protocol_logLower` and `ratLogPadeGeOne`), `klTangentHi_eqv_chiSq` (bridging directly to `Protocol.chiSqFin`), and `gibbs_kl_nonneg` proving `KL(pi || q) >= 1 - sum q_k >= 0` for any tangent-sound `LogLaw` and sub-probability `q`.
- **Theorem 7 & Eq. (4) Sandwich**: `crossEntropy_eqv_entropy_add_kl`, `thm7a_lower_bound`, `thm7b_upper_bound`, `thm7_eq4_interval_sandwich`, and `thm7_price_interval_width_and_pad` proving the exact `QInterval` enclosure `[L_bar, L_bar + log(1/m_0)]` with width `log(1/m_0)` independent of `pi` and `q`.
- **Corollary 8 Divergence**: `cor8_exists_weight_le_inv_n` (constructive pigeonhole witness `q_k <= 1/N`) and `cor8_harmonic_dyadic_divergence` (`H_{2^m} >= 1 + m/2`).
- **Proposition 9 Minimax Schedules & Redundancy-Capacity**: `prop9_uniform_sum_one`, `prop9_uniform_kl_le_logN`, `prop9_harmonic_sum_one`, `prop9_harmonic_strict_decreasing`, `prop9d_harmonic_nonincreasing_kl_le_logH` (`KL(pi || q^{harm}) <= log(H_N)` for all non-increasing `pi`), and `prop9c_redundancy_capacity_lower` (`sum w_j KL(pi_j || q) >= sum w_j KL(pi_j || piBar_w)`).
- **Theorem 10 Learned Laplace-Smoothed Schedule**: `thm10_learned_sched_ge_floor` (`q_hat_k >= eps / N > 0`), `thm10_learned_sched_sum_one` (`sum q_hat_k = 1` identically for any arbitrary/adversarial counts), `thm10a_adversarial_counts_lineage_valid`, `thm10b_pathwise_kl_ceiling` (`KL(pi || q_hat) <= log(N / eps)`), and `thm10b_poisoned_counts_dominance`.
- **Theorem 11 Level-Tuned Geometric Grid**: `thm11_gridRho_in_unit_open` (`rho = L / (L + 1) in (0, 1)`), `thm11_gridLam_strictly_admissible` (`0 < lam_j = rho^{j+1}/m_0 < 1/m_0` for all `j >= 0`), `thm11a_grid_factor_pos_floor` (`1 + lam_j(X - m_0) >= 1 - rho > 0`), `thm11a_mixture_preserves_supermartingale`, `thm11b_mixture_dominates_component`, and `thm11b_grid_resolution_bracket`.

### 2.5 Pillar 5: Commit-Reveal Dual-Arm Credentials and 8/8 Adversarial BugCert Disproofs

`lean/SkillCert/Proofs/CommitReveal.lean` (`11` public theorems) instantiates `ConstellationCore.Protocol.TransSys` and `ConstellationCore.CryptoPrim.sha256Bytes` to prove:
- `commit_reveal_invariant_reachable`: every reachable state preserves log order `b_0 < b_1 < b_2 < b_3`, commitment opening, and arm-hash binding.
- `elond_index_no_rollback`, `lineage_attempt_no_rollback`, and `abort_preserves_consumed_indices`: aborting an exam NEVER refunds `elondIndex` or `lineageAttempt`.
- `verifyCredentialCheck_sound`, `commit_reveal_nist_anchor_sound`, and `dual_arm_tamper_detected`: Algorithm 1 soundness anchored to NIST FIPS 180-4 SHA-256 vectors.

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
- **Anti-Goodhart Dual-TCB (`0.6012%` Tier-1):** `lean/SkillCert/Spec/SecuritySpec.lean` is `39` code LOC out of `6,487` project-owned LOC (`0.6012% <= 1.50%`, with vendored `ConstellationCoreSingle.lean` `5,169` LOC strictly excluded from the Tier-1 denominator; full-repo inclusive `39 / 11,656 = 0.3346%`, exact `0`-LOC delta vs. `rc trust-audit boundary`). All `20/20` hard-negative scanner self-tests pass.
- **Reuse & Mutant Audits:** `rc trust-audit reuse-audit --require-core-pin --strict` reports `PIN_VERIFIED`, `55` canon references across `8/13` pillars, `0` duplicate candidates; `rc trust-audit mutant-audit --strict` reports `0` vacuities, `0` sorry/admit, `106` `#guard_msgs` pins, `8` negative controls.
- **Channel-1 Read-Only Audit:** `scripts/channel1_connectome_audit.py` passes `5/5` skill-registry scenarios strictly read-only (`?mode=ro`, `0` external writes, `0 B` GPU).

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
