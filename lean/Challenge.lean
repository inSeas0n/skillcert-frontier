/-
  Challenge — Palomar Mirror of Headline 5-Pillar Anytime-Valid, Resubmission-Proof & Verifiable
  Skill Registry Admission Theorems, Remark 2 e-BH Collapse & 8 Constructive BugCert Disproofs
  (Chettupalli & Dingari, arXiv:2611.40028).
  Restates 30 anonymous headline examples and pins all 111 domain theorems via
  `#guard_msgs (whitespace := lax) in #print axioms` confirming strictly <= {propext}
  (33 zero-axiom [], 78 [propext]; 0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 native_decide).
-/
import SkillCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open ConstellationCore.RatInterval
open SkillCert.Core
open SkillCert.Spec
open SkillCert.Proofs.BettingMartingale
open SkillCert.Proofs.StoppedEBH
open SkillCert.Proofs.LineageELond
open SkillCert.Proofs.ResubmissionPrice
open SkillCert.Proofs.CommitReveal
open SkillCert.BugInjection
open SkillCert.Proofs.Compositional

/-! ### Pillar 1: Paired-Arm Betting Wealth, Discrete Ville & Futility Monotonicity (Prop. 1, Sec. 4.2) -/

example {d delta : RatQ}
    (hdLo : RatQ.le (RatQ.neg RatQ.one) d) (hdHi : RatQ.le d RatQ.one)
    (hdelLo : RatQ.lt (RatQ.neg RatQ.one) delta) (hdelHi : RatQ.lt delta RatQ.one) :
    PairedScoreSpec d (scoreX d) delta (nullM0 delta) :=
  paired_score_transform_sound hdLo hdHi hdelLo hdelHi

example {lam x m0 : RatQ}
    (hbet : AdmissibleBetSpec lam m0) (hx : RatQ.le RatQ.zero x) :
    RatQ.le RatQ.zero (betFactor lam x m0) :=
  betFactor_nonneg hbet hx

example {w lam m0 : RatQ} {bs : List (RatQ × RatQ × BettingTree)}
    (hw : RatQ.le RatQ.zero w) (hlam : RatQ.le RatQ.zero lam)
    (hsum1 : RatQ.eqv (branchProbSum bs) RatQ.one) (hnull : RatQ.le (branchMeanX bs) m0) :
    SupermartingaleStepSpec w (branchNextExpWealth w lam m0 bs) :=
  one_step_supermartingale_sound hw hlam hsum1 hnull

example {alpha : RatQ} {t : BettingTree}
    (halpha : RatQ.le RatQ.zero alpha) (hv : ValidNullBettingTree alpha t)
    (hK0 : RatQ.eqv t.rootWealth RatQ.one) :
    VilleAdmitBoundSpec alpha (treeAdmitProb t) :=
  prop1_ville_unit_wealth halpha hv hK0

example {alpha : RatQ} {t : BettingTree} (mask : RatQ → Bool)
    (halpha : RatQ.le RatQ.zero alpha) (hv : ValidNullBettingTree alpha t)
    (hK0 : RatQ.eqv t.rootWealth RatQ.one) :
    VilleAdmitBoundSpec alpha (treeAdmitProb (applyFutilityMask mask t)) :=
  prop1_futility_preserves_ville mask halpha hv hK0

example {k lam drift : RatQ}
    (hk : RatQ.lt RatQ.zero k) (hlam : RatQ.lt RatQ.zero lam) (hdrift : RatQ.lt RatQ.zero drift) :
    RatQ.lt k (RatQ.mul k (RatQ.add RatQ.one (RatQ.mul lam drift))) :=
  stale_baseline_breaks_supermartingale hk hlam hdrift

/-! ### Pillar 2: Remark 2 Impossibility — Stopped e-BH Collapse -/

example {alpha kPrev lam lamBar x m0 : RatQ}
    (halpha : RatQ.lt RatQ.zero alpha) (hkPrev0 : RatQ.le RatQ.zero kPrev)
    (hkPrevLt : RatQ.lt (RatQ.mul alpha kPrev) RatQ.one)
    (hlam0 : RatQ.le RatQ.zero lam) (hlamCap : RatQ.le lam lamBar)
    (hx1 : RatQ.le x RatQ.one) (hm01 : RatQ.le m0 RatQ.one) :
    let kTau := RatQ.mul kPrev (betFactor lam x m0)
    RatQ.lt (RatQ.mul alpha kTau) (stoppedOvershootFactor lamBar m0) ∧
    RatQ.lt kTau (stoppedEValCeiling alpha lamBar m0 halpha) :=
  remark2_stopped_wealth_strict_ceiling halpha hkPrev0 hkPrevLt hlam0 hlamCap hx1 hm01

example {alpha kPrev lam x m0 : RatQ}
    (halpha : RatQ.lt RatQ.zero alpha) (hm0 : RatQ.lt RatQ.zero m0) (hm01 : RatQ.le m0 RatQ.one)
    (hkPrev0 : RatQ.le RatQ.zero kPrev) (hkPrevLt : RatQ.lt (RatQ.mul alpha kPrev) RatQ.one)
    (hbet : AdmissibleBetSpec lam m0) (hx1 : RatQ.le x RatQ.one) :
    RatQ.lt (RatQ.mul (RatQ.mul alpha m0) (RatQ.mul kPrev (betFactor lam x m0))) RatQ.one :=
  remark2_universal_cap_ceiling halpha hm0 hm01 hkPrev0 hkPrevLt hbet hx1

example {alpha lamBar m0 : RatQ} {es : List RatQ}
    (hAll : ∀ e, e ∈ es → RatQ.lt (RatQ.mul alpha e) (stoppedOvershootFactor lamBar m0))
    (hPos : 0 < ebhAdmitCount alpha es) :
    StoppedEBHThresholdSpec es.length (ebhAdmitCount alpha es) lamBar m0 :=
  remark2_stopped_ebh_collapse hAll hPos

example :
    RatQ.eqv (stoppedOvershootFactor (scMkQ 1 2) (scMkQ 1 2)) (scMkQ 5 4) ∧
    checkStoppedEBHFeasible 20 16 (scMkQ 1 2) (scMkQ 1 2) = false ∧
    checkStoppedEBHFeasible 20 17 (scMkQ 1 2) (scMkQ 1 2) = true :=
  remark2_prpl_half_80pct

example :
    ebhAdmitCount (scMkQ 1 20) (List.replicate 16 (RatQ.ofInt 24) ++ List.replicate 4 (RatQ.ofInt 1)) = 0 :=
  remark2_concrete_m20_16crossed_admits_zero

/-! ### Pillar 3: Lineage α-Spending & Online e-LOND (Props. 3, 5, Sec. 4.3) -/

example {n : Nat} {alpha : RatQ} {q : Fin n → RatQ}
    (halpha0 : RatQ.le RatQ.zero alpha) (halpha1 : RatQ.le alpha RatQ.one)
    (hqNonneg : ∀ i, RatQ.le RatQ.zero (q i)) (hqLe1 : ∀ i, RatQ.le (q i) RatQ.one)
    (hqSum : RatQ.le (sumFinRatQ q) RatQ.one) :
    RatQ.le (lineageFailProb (fun i => lineageLevel alpha (q i))) alpha :=
  prop5a_lineage_union_bound halpha0 halpha1 hqNonneg hqLe1 hqSum

example :
    RatQ.lt (scMkQ 42 100) (constResubFailProb (scMkQ 27 1000) 20) ∧
    RatQ.lt (scMkQ 64 100) (constResubFailProb (scMkQ 1 20) 20) ∧
    RatQ.lt (scMkQ 1 20) (constResubFailProb (scMkQ 27 1000) 20) :=
  prop5b_tightness_20_retries_exceeds_alpha

example (alpha gammaT gammaLinK : RatQ) (prevAdmissions : Nat) :
    DeployedLevelCapSpec
      (elondLevel alpha gammaT prevAdmissions)
      (lineageLevel alpha gammaLinK)
      (deployedLevel alpha gammaT gammaLinK prevAdmissions) :=
  prop3_deployed_level_both_caps alpha gammaT gammaLinK prevAdmissions

example {T : Nat} {alpha : RatQ} {gamma expE : Fin T → RatQ}
    (halpha : RatQ.le RatQ.zero alpha)
    (hgammaNonneg : ∀ t, RatQ.le RatQ.zero (gamma t))
    (hgammaSum : RatQ.le (sumFinRatQ gamma) RatQ.one)
    (heVal : ∀ t, RatQ.le (expE t) RatQ.one) :
    RatQ.le (sumFinRatQ (fun t => RatQ.mul (RatQ.mul alpha (gamma t)) (expE t))) alpha :=
  elond_fdr_sum_bound halpha hgammaNonneg hgammaSum heVal

example (alpha gammaT : RatQ) (prefixHist future1 future2 : List Bool) :
    predictableElondLevel alpha gammaT prefixHist.length (prefixHist ++ future1) =
    predictableElondLevel alpha gammaT prefixHist.length (prefixHist ++ future2) :=
  elond_predictable_level_invariant_to_future alpha gammaT prefixHist future1 future2

/-! ### Pillar 4: Information-Theoretic Price of Resubmission-Proofness (Thm. 7, Prop. 9, Thms. 10–11) -/

example {n : Nat} (pi q : Fin n → RatQ) :
    GibbsKLNonnegSpec pi q (klTangentLo pi q) :=
  klTangentLo_gibbs_nonneg pi q

example {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C) (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    (∀ i : Fin n, RatQ.le RatQ.zero (pi i)) ∧
    RatQ.eqv (sumFinRatQ pi) RatQ.one ∧
    (∀ i : Fin n, RatQ.lt RatQ.zero (q i)) ∧
    RatQ.le (sumFinRatQ q) RatQ.one →
    C.le C.zero (klLog C L pi q hpi hq) :=
  gibbs_kl_nonneg C L pi q hpi hq

example (N : Nat) (hN : 0 < N) :
    RatQ.eqv (sumFinRatQ (uniformSched N hN)) RatQ.one :=
  prop9_uniform_sum_one N hN

example (N : Nat) (hN : 0 < N) :
    RatQ.eqv (sumFinRatQ (harmonicSched N hN)) RatQ.one :=
  prop9_harmonic_sum_one N hN

example {N : Nat} (hN : 0 < N) (eps : RatQ) (counts : Fin N → Nat) :
    RatQ.eqv (sumFinRatQ (learnedSched N hN eps counts)) RatQ.one :=
  thm10_learned_sched_sum_one hN eps counts

example {N : Nat} (hN : 0 < N) {alpha eps : RatQ}
    (halpha : RatQ.le RatQ.zero alpha)
    (heps0 : RatQ.lt RatQ.zero eps) (heps1 : RatQ.le eps RatQ.one)
    (counts : Fin N → Nat) :
    LineageSpendingSpec alpha (learnedSched N hN eps counts) :=
  thm10a_adversarial_counts_lineage_valid hN halpha heps0 heps1 counts

example {L m0 : RatQ} (hL : RatQ.lt RatQ.zero L) (hm0 : RatQ.lt RatQ.zero m0) (j : Nat) :
    RatQ.lt RatQ.zero (gridLam L m0 hL hm0 j) ∧
    RatQ.lt (RatQ.mul (gridLam L m0 hL hm0 j) m0) RatQ.one ∧
    AdmissibleBetSpec (gridLam L m0 hL hm0 j) m0 :=
  thm11_gridLam_strictly_admissible hL hm0 j

example {M : Nat} (w kPrev kNextExp : Fin M → RatQ)
    (hw : ∀ j, RatQ.le RatQ.zero (w j))
    (hcomp : ∀ j, SupermartingaleStepSpec (kPrev j) (kNextExp j)) :
    SupermartingaleStepSpec (mixtureWealth w kPrev) (mixtureWealth w kNextExp) :=
  thm11a_mixture_preserves_supermartingale w kPrev kNextExp hw hcomp

/-! ### Pillar 5: Commit-Reveal Protocol, Anti-Abort, BugCert Disproofs & Dual-TCB -/

example (b0 t0 k0 r0 : Nat) (skillBytes secret salt theta beacon arm0 arm1 : List Nat) :
    ∀ s : RegistryState,
      Reachable (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1) s →
      CommitRevealSafetyInv b0 t0 k0 skillBytes secret salt theta beacon arm0 arm1 s :=
  commit_reveal_invariant_reachable b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1

example (b0 t0 k0 r0 : Nat) (skillBytes secret salt theta beacon arm0 arm1 : List Nat)
    {s0 s : RegistryState}
    (hr : ReachableFrom (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1) s0 s)
    (hlt : s.lineageAttempt < s0.lineageAttempt) : False :=
  lineage_attempt_no_rollback b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1 hr hlt

example :
    allSlotsPass allEightBugCertSlots = true ∧
    (∀ s, s ∈ allEightBugCertSlots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass) :=
  bugcert_all_eight_slots_pass

example :
    (∀ st, Reachable (obsSys w7Init w7CleanStep w7Viol) st → noViolation st) ∧
    ¬ (∀ st, Reachable (obsSys w7Init w7BuggyStep w7Viol) st → noViolation st) :=
  bug_w7_protocol_obsSys_separation

example (tier1 owned vendor : Nat) : AntiGoodhartDualTcbSpec tier1 owned vendor :=
  anti_goodhart_dual_tcb_dominance tier1 owned vendor

example :
    let hN : 0 < 2 := by decide
    let alpha := scMkQ 1 20
    let eps := scMkQ 1 10
    let gammaT := scMkQ 1 5
    let m0 := scMkQ 1 2
    let Lval := RatQ.ofInt 5
    let lBar := RatQ.ofInt 3
    let logInvM0 := scMkQ 7 10
    let counts : Fin 2 → Nat := fun i => if i.val = 0 then 3 else 1
    let pi : Fin 2 → RatQ := fun _ => scMkQ 1 2
    let t : BettingTree := BettingTree.stop RatQ.one false false
    let qHat := learnedSched 2 hN eps counts
    let kAttempt : Fin 2 := ⟨0, by decide⟩
    let dep := deployedLevel alpha gammaT (qHat kAttempt) 0
    have hLPos : RatQ.lt RatQ.zero Lval := by decide
    have hm0Pos : RatQ.lt RatQ.zero m0 := by decide
    have hM0Nonneg : RatQ.le RatQ.zero logInvM0 := by decide
    have heps0 : RatQ.lt RatQ.zero eps := by decide
    have heps1 : RatQ.le eps RatQ.one := by decide
    have hqPos : ∀ i : Fin 2, RatQ.lt RatQ.zero (qHat i) := fun i =>
      RatQ.lt_of_lt_of_le
        (thm10_learned_sched_ge_floor hN heps0 heps1 counts i).1
        (thm10_learned_sched_ge_floor hN heps0 heps1 counts i).2
    VilleAdmitBoundSpec alpha (treeAdmitProb (applyFutilityMask (fun _ => false) t)) ∧
    DeployedLevelCapSpec (elondLevel alpha gammaT 0) (lineageLevel alpha (qHat kAttempt)) dep ∧
    LineageSpendingSpec alpha qHat ∧
    AdmissibleBetSpec (gridLam Lval m0 hLPos hm0Pos 0) m0 ∧
    (RatQ.le RatQ.zero (klTangentLo pi qHat) ∧
      RatQ.le (klTangentLo pi qHat) (klTangentHi pi qHat hqPos) ∧
      ResubmissionPriceSpec lBar (thm7PriceQInterval lBar logInvM0 hM0Nonneg)) ∧
    (∀ s : RegistryState,
      Reachable (registryTransSys 10 0 0 0 [0x61] [0x62] [0x63] [0x64] [0x65] [0x66] [0x67]) s →
      CommitRevealSafetyInv 10 0 0 [0x61] [0x62] [0x63] [0x64] [0x65] [0x66] [0x67] s) :=
  skillcert_five_pillar_crown_inhabited_witness

/-! ### Palomar `#guard_msgs` Axiom Ceiling Pins (111 Domain Theorems, strictly <= {propext}) -/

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
