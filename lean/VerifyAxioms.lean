/-
  VerifyAxioms — Exhaustive `#guard_msgs` Axiom Audit Across All 170 Public Project Theorems
  Verifies strictly `<= {propext}` (33 [], 137 [propext]; 0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 native_decide).
-/
import SkillCert

/-- info: 'SkillCert.BugInjection.bug_w1_stale_baseline_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bug_w1_stale_baseline_disproof

/-- info: 'SkillCert.BugInjection.bug_w2_unspent_resubmission_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bug_w2_unspent_resubmission_disproof

/-- info: 'SkillCert.BugInjection.bug_w3_stopped_ebh_collapse_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bug_w3_stopped_ebh_collapse_disproof

/-- info: 'SkillCert.BugInjection.bug_w4_inadmissible_bet_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bug_w4_inadmissible_bet_disproof

/-- info: 'SkillCert.BugInjection.bug_w5_overspent_schedule_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bug_w5_overspent_schedule_disproof

/-- info: 'SkillCert.BugInjection.bug_w6_post_reveal_commit_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bug_w6_post_reveal_commit_disproof

/-- info: 'SkillCert.BugInjection.bug_w6_protocol_obsSys_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bug_w6_protocol_obsSys_separation

/-- info: 'SkillCert.BugInjection.bug_w7_abort_reset_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bug_w7_abort_reset_disproof

/-- info: 'SkillCert.BugInjection.bug_w7_protocol_obsSys_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bug_w7_protocol_obsSys_separation

/-- info: 'SkillCert.BugInjection.bug_w8_nonpredictable_elond_peek_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bug_w8_nonpredictable_elond_peek_disproof

/-- info: 'SkillCert.BugInjection.bugcert_all_eight_slots_pass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bugcert_all_eight_slots_pass

/-- info: 'SkillCert.BugInjection.bugcert_nonvacuous_w1_to_w4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.BugInjection.bugcert_nonvacuous_w1_to_w4

/-- info: 'SkillCert.Core.scInt_mul_right_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scInt_mul_right_comm

/-- info: 'SkillCert.Core.scInt_add_right_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scInt_add_right_comm

/-- info: 'SkillCert.Core.scInt_mul_nonneg_of_nonpos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scInt_mul_nonneg_of_nonpos

/-- info: 'SkillCert.Core.scEqv_neg_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scEqv_neg_congr

/-- info: 'SkillCert.Core.scEqv_add_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scEqv_add_congr

/-- info: 'SkillCert.Core.scEqv_sub_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scEqv_sub_congr

/-- info: 'SkillCert.Core.scEqv_mul_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scEqv_mul_congr

/-- info: 'SkillCert.Core.scLe_of_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scLe_of_eqv_left

/-- info: 'SkillCert.Core.scLe_of_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scLe_of_eqv_right

/-- info: 'SkillCert.Core.scLt_of_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scLt_of_eqv_left

/-- info: 'SkillCert.Core.scLt_of_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scLt_of_eqv_right

/-- info: 'SkillCert.Core.scAdd_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scAdd_zero

/-- info: 'SkillCert.Core.scZero_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scZero_add

/-- info: 'SkillCert.Core.scAdd_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scAdd_assoc

/-- info: 'SkillCert.Core.scAdd_neg_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scAdd_neg_self

/-- info: 'SkillCert.Core.scSub_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSub_self

/-- info: 'SkillCert.Core.scNeg_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scNeg_neg

/-- info: 'SkillCert.Core.scNeg_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scNeg_add

/-- info: 'SkillCert.Core.scMul_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scMul_one

/-- info: 'SkillCert.Core.scOne_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scOne_mul

/-- info: 'SkillCert.Core.scMul_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scMul_zero

/-- info: 'SkillCert.Core.scZero_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scZero_mul

/-- info: 'SkillCert.Core.scMul_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scMul_assoc

/-- info: 'SkillCert.Core.scNeg_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scNeg_mul

/-- info: 'SkillCert.Core.scMul_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scMul_neg

/-- info: 'SkillCert.Core.scMul_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scMul_add

/-- info: 'SkillCert.Core.scAdd_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scAdd_mul

/-- info: 'SkillCert.Core.scMul_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scMul_sub

/-- info: 'SkillCert.Core.scSub_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSub_mul

/-- info: 'SkillCert.Core.scAdd_sub_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scAdd_sub_cancel

/-- info: 'SkillCert.Core.scSub_add_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSub_add_cancel

/-- info: 'SkillCert.Core.scSub_nonneg_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSub_nonneg_iff

/-- info: 'SkillCert.Core.scSub_pos_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSub_pos_of_lt

/-- info: 'SkillCert.Core.scMul_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scMul_pos

/-- info: 'SkillCert.Core.scMul_lt_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scMul_lt_mul_of_pos_left

/-- info: 'SkillCert.Core.scMul_lt_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scMul_lt_mul_of_pos_right

/-- info: 'SkillCert.Core.scDivPos_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scDivPos_pos

/-- info: 'SkillCert.Core.scDivPos_mul_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scDivPos_mul_cancel

/-- info: 'SkillCert.Core.scMul_divPos_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scMul_divPos_cancel

/-- info: 'SkillCert.Core.scDivPos_le_divPos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scDivPos_le_divPos_right

/-- info: 'SkillCert.Core.scDivPos_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scDivPos_eqv_congr

/-- info: 'SkillCert.Core.scOne_divPos_anti' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scOne_divPos_anti

/-- info: 'SkillCert.Core.scDivPos_mul_divPos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scDivPos_mul_divPos

/-- info: 'SkillCert.Core.scSumFinRatQ_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSumFinRatQ_congr

/-- info: 'SkillCert.Core.scSumFinRatQ_le_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSumFinRatQ_le_sum

/-- info: 'SkillCert.Core.scSumFinRatQ_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSumFinRatQ_add

/-- info: 'SkillCert.Core.scSumFinRatQ_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSumFinRatQ_sub

/-- info: 'SkillCert.Core.scSumFinRatQ_mul_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSumFinRatQ_mul_left

/-- info: 'SkillCert.Core.scSumFinRatQ_mul_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSumFinRatQ_mul_right

/-- info: 'SkillCert.Core.scSumFinRatQ_const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSumFinRatQ_const

/-- info: 'SkillCert.Core.scSumFinRatQ_swap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSumFinRatQ_swap

/-- info: 'SkillCert.Core.scSumList_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSumList_nonneg

/-- info: 'SkillCert.Core.scSumList_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scSumList_append

/-- info: 'SkillCert.Core.scProdList_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scProdList_nonneg

/-- info: 'SkillCert.Core.scPow_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scPow_nonneg

/-- info: 'SkillCert.Core.scPow_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scPow_pos

/-- info: 'SkillCert.Core.scPow_le_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scPow_le_one

/-- info: 'SkillCert.Core.scPow_anti' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scPow_anti

/-- info: 'SkillCert.Core.scHarmonic_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Core.scHarmonic_pos

/-- info: 'SkillCert.Proofs.BettingMartingale.paired_score_transform_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.paired_score_transform_sound

/-- info: 'SkillCert.Proofs.BettingMartingale.checkAdmissibleBet_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.checkAdmissibleBet_iff

/-- info: 'SkillCert.Proofs.BettingMartingale.betFactor_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.betFactor_nonneg

/-- info: 'SkillCert.Proofs.BettingMartingale.futilityFactor_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.futilityFactor_nonneg

/-- info: 'SkillCert.Proofs.BettingMartingale.wealthPath_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.wealthPath_nonneg

/-- info: 'SkillCert.Proofs.BettingMartingale.branchNextExpWealth_expand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.branchNextExpWealth_expand

/-- info: 'SkillCert.Proofs.BettingMartingale.one_step_supermartingale_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.one_step_supermartingale_sound

/-- info: 'SkillCert.Proofs.BettingMartingale.prop1_optional_stopping_exp_le_root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.prop1_optional_stopping_exp_le_root

/-- info: 'SkillCert.Proofs.BettingMartingale.prop1_optional_stopping_evalue' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.prop1_optional_stopping_evalue

/-- info: 'SkillCert.Proofs.BettingMartingale.prop1_discrete_ville_inequality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.prop1_discrete_ville_inequality

/-- info: 'SkillCert.Proofs.BettingMartingale.prop1_ville_unit_wealth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.prop1_ville_unit_wealth

/-- info: 'SkillCert.Proofs.BettingMartingale.validTree_nonnegProbs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.validTree_nonnegProbs

/-- info: 'SkillCert.Proofs.BettingMartingale.prop1_futility_monotonicity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.prop1_futility_monotonicity

/-- info: 'SkillCert.Proofs.BettingMartingale.prop1_futility_preserves_ville' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.prop1_futility_preserves_ville

/-- info: 'SkillCert.Proofs.BettingMartingale.stale_baseline_breaks_supermartingale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.stale_baseline_breaks_supermartingale

/-- info: 'SkillCert.Proofs.BettingMartingale.stale_baseline_witness_exceeds_threshold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.BettingMartingale.stale_baseline_witness_exceeds_threshold

/-- info: 'SkillCert.Proofs.CommitReveal.commit_reveal_inv_preserved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.commit_reveal_inv_preserved

/-- info: 'SkillCert.Proofs.CommitReveal.commit_reveal_invariant_reachable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.commit_reveal_invariant_reachable

/-- info: 'SkillCert.Proofs.CommitReveal.elond_index_epoch_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.elond_index_epoch_mono

/-- info: 'SkillCert.Proofs.CommitReveal.elond_index_no_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.elond_index_no_rollback

/-- info: 'SkillCert.Proofs.CommitReveal.lineage_attempt_epoch_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.lineage_attempt_epoch_mono

/-- info: 'SkillCert.Proofs.CommitReveal.lineage_attempt_no_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.lineage_attempt_no_rollback

/-- info: 'SkillCert.Proofs.CommitReveal.admitted_count_epoch_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.admitted_count_epoch_mono

/-- info: 'SkillCert.Proofs.CommitReveal.abort_preserves_consumed_indices' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.abort_preserves_consumed_indices

/-- info: 'SkillCert.Proofs.CommitReveal.verifyCredentialCheck_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.verifyCredentialCheck_sound

/-- info: 'SkillCert.Proofs.CommitReveal.commit_reveal_nist_anchor_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.commit_reveal_nist_anchor_sound

/-- info: 'SkillCert.Proofs.CommitReveal.dual_arm_tamper_detected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.CommitReveal.dual_arm_tamper_detected

/-- info: 'SkillCert.Proofs.Compositional.anti_goodhart_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.Compositional.anti_goodhart_dual_tcb_dominance

/-- info: 'SkillCert.Proofs.Compositional.ratq_mkNorm_canonical_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.Compositional.ratq_mkNorm_canonical_bridge

/-- info: 'SkillCert.Proofs.Compositional.skillcert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.Compositional.skillcert_wire_json_lf_hygiene

/-- info: 'SkillCert.Proofs.Compositional.skillcert_five_pillar_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.Compositional.skillcert_five_pillar_crown

/-- info: 'SkillCert.Proofs.Compositional.skillcert_five_pillar_crown_inhabited_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.Compositional.skillcert_five_pillar_crown_inhabited_witness

/-- info: 'SkillCert.Proofs.Compositional.skillcert_all_witnesses_and_bugcerts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.Compositional.skillcert_all_witnesses_and_bugcerts

/-- info: 'SkillCert.Proofs.Compositional.skillcert_ratinterval_check_bridges' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.Compositional.skillcert_ratinterval_check_bridges

/-- info: 'SkillCert.Proofs.Compositional.skillcert_buggy_point_refutations' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.Compositional.skillcert_buggy_point_refutations

/-- info: 'SkillCert.Proofs.LineageELond.prop3_lineage_spending_sum_le_alpha' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.prop3_lineage_spending_sum_le_alpha

/-- info: 'SkillCert.Proofs.LineageELond.prop5a_survival_prod_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.prop5a_survival_prod_bounds

/-- info: 'SkillCert.Proofs.LineageELond.prop5a_product_le_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.prop5a_product_le_sum

/-- info: 'SkillCert.Proofs.LineageELond.prop5a_lineage_union_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.prop5a_lineage_union_bound

/-- info: 'SkillCert.Proofs.LineageELond.prop5b_const_resub_strict_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.prop5b_const_resub_strict_mono

/-- info: 'SkillCert.Proofs.LineageELond.prop5b_tightness_20_retries_exceeds_alpha' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.prop5b_tightness_20_retries_exceeds_alpha

/-- info: 'SkillCert.Proofs.LineageELond.prop3_deployed_level_both_caps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.prop3_deployed_level_both_caps

/-- info: 'SkillCert.Proofs.LineageELond.elond_level_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.elond_level_nonneg

/-- info: 'SkillCert.Proofs.LineageELond.elond_level_mono_admissions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.elond_level_mono_admissions

/-- info: 'SkillCert.Proofs.LineageELond.elond_fdr_one_line_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.elond_fdr_one_line_step

/-- info: 'SkillCert.Proofs.LineageELond.elond_fdr_sum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.elond_fdr_sum_bound

/-- info: 'SkillCert.Proofs.LineageELond.elond_predictable_level_invariant_to_future' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.elond_predictable_level_invariant_to_future

/-- info: 'SkillCert.Proofs.LineageELond.checkLineageSchedule_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.LineageELond.checkLineageSchedule_sound

/-- info: 'SkillCert.Proofs.ResubmissionPrice.logLaw_in_ratLogQInterval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.logLaw_in_ratLogQInterval

/-- info: 'SkillCert.Proofs.ResubmissionPrice.logLaw_one_eqv_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.logLaw_one_eqv_zero

/-- info: 'SkillCert.Proofs.ResubmissionPrice.ratLogLo_eqv_protocol_logLower' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.ratLogLo_eqv_protocol_logLower

/-- info: 'SkillCert.Proofs.ResubmissionPrice.klTangentLo_eqv_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.klTangentLo_eqv_sub

/-- info: 'SkillCert.Proofs.ResubmissionPrice.klTangentLo_gibbs_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.klTangentLo_gibbs_nonneg

/-- info: 'SkillCert.Proofs.ResubmissionPrice.klTangentHi_eqv_chiSq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.klTangentHi_eqv_chiSq

/-- info: 'SkillCert.Proofs.ResubmissionPrice.kl_tangent_lo_zero_axiom_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.kl_tangent_lo_zero_axiom_witness

/-- info: 'SkillCert.Proofs.ResubmissionPrice.kl_tangent_ratq_constructive_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.kl_tangent_ratq_constructive_witness

/-- info: 'SkillCert.Proofs.ResubmissionPrice.klLog_in_tangent_bracket' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.klLog_in_tangent_bracket

/-- info: 'SkillCert.Proofs.ResubmissionPrice.gibbs_kl_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.gibbs_kl_nonneg

/-- info: 'SkillCert.Proofs.ResubmissionPrice.klLog_mem_klTangentQInterval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.klLog_mem_klTangentQInterval

/-- info: 'SkillCert.Proofs.ResubmissionPrice.crossEntropy_eqv_entropy_add_kl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.crossEntropy_eqv_entropy_add_kl

/-- info: 'SkillCert.Proofs.ResubmissionPrice.entropyLog_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.entropyLog_nonneg

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm7a_lower_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm7a_lower_bound

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm7b_upper_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm7b_upper_bound

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm7_eq4_interval_sandwich' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm7_eq4_interval_sandwich

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm7_rat_price_enclosure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm7_rat_price_enclosure

/-- info: 'SkillCert.Proofs.ResubmissionPrice.prop9d_exists_weight_le_inv_n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.prop9d_exists_weight_le_inv_n

/-- info: 'SkillCert.Proofs.ResubmissionPrice.harmonic_dyadic_divergence' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.harmonic_dyadic_divergence

/-- info: 'SkillCert.Proofs.ResubmissionPrice.prop9_uniform_sum_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.prop9_uniform_sum_one

/-- info: 'SkillCert.Proofs.ResubmissionPrice.prop9_uniform_kl_le_logN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.prop9_uniform_kl_le_logN

/-- info: 'SkillCert.Proofs.ResubmissionPrice.prop9_harmonic_sum_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.prop9_harmonic_sum_one

/-- info: 'SkillCert.Proofs.ResubmissionPrice.prop9_harmonic_strict_decreasing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.prop9_harmonic_strict_decreasing

/-- info: 'SkillCert.Proofs.ResubmissionPrice.prop9c_redundancy_capacity_lower' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.prop9c_redundancy_capacity_lower

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm10_learned_sched_ge_floor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm10_learned_sched_ge_floor

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm10_learned_sched_sum_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm10_learned_sched_sum_one

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm10a_adversarial_counts_lineage_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm10a_adversarial_counts_lineage_valid

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm10b_pathwise_kl_ceiling' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm10b_pathwise_kl_ceiling

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm11_gridRho_in_unit_open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm11_gridRho_in_unit_open

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm11_gridLam_strictly_admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm11_gridLam_strictly_admissible

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm11a_mixture_preserves_supermartingale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm11a_mixture_preserves_supermartingale

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm11b_mixture_dominates_component' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm11b_mixture_dominates_component

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm11b_grid_resolution_bracket' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm11b_grid_resolution_bracket

/-- info: 'SkillCert.Proofs.ResubmissionPrice.prop9d_harmonic_nonincreasing_kl_le_logH' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.prop9d_harmonic_nonincreasing_kl_le_logH

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm10b_poisoned_counts_dominance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm10b_poisoned_counts_dominance

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm11a_grid_factor_pos_floor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm11a_grid_factor_pos_floor

/-- info: 'SkillCert.Proofs.ResubmissionPrice.thm7_price_interval_width_and_pad' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.ResubmissionPrice.thm7_price_interval_width_and_pad

/-- info: 'SkillCert.Proofs.StoppedEBH.betFactor_le_overshoot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.betFactor_le_overshoot

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_stopped_wealth_strict_ceiling' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_stopped_wealth_strict_ceiling

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_universal_overshoot_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_universal_overshoot_eqv

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_universal_cap_ceiling' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_universal_cap_ceiling

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_ebh_clearing_zero_below_threshold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_ebh_clearing_zero_below_threshold

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_ebh_cannot_admit_below_threshold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_ebh_cannot_admit_below_threshold

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_stopped_ebh_collapse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_stopped_ebh_collapse

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_ebh_admits_zero_when_crossings_le_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_ebh_admits_zero_when_crossings_le_bound

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_prpl_half_80pct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_prpl_half_80pct

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_prpl_3quarter_73pct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_prpl_3quarter_73pct

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_agrapa_half_67pct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_agrapa_half_67pct

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_universal_50pct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_universal_50pct

/-- info: 'SkillCert.Proofs.StoppedEBH.remark2_concrete_m20_16crossed_admits_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Proofs.StoppedEBH.remark2_concrete_m20_16crossed_admits_zero

/-- info: 'SkillCert.Spec.ratLogLo_le_ratLogHi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SkillCert.Spec.ratLogLo_le_ratLogHi
