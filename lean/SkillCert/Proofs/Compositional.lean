/-
  SkillCert.Proofs.Compositional — 5-Pillar Compositional Safety Crown, Anti-Goodhart Dual-TCB,
  `ConstellationCore.RatQ.mkNorm` Canonical Bridge & `WireJson` LF Hygiene (`arXiv:2611.40028`).
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Spec.BettingMartingale
import SkillCert.Spec.StoppedEBH
import SkillCert.Spec.LineageELond
import SkillCert.Spec.ResubmissionPrice
import SkillCert.Spec.CommitReveal
import SkillCert.Core
import SkillCert.Proofs.BettingMartingale
import SkillCert.Proofs.StoppedEBH
import SkillCert.Proofs.LineageELond
import SkillCert.Proofs.ResubmissionPrice
import SkillCert.Proofs.CommitReveal
import SkillCert.BugInjection.AdmissionFailureDisproofs

namespace SkillCert.Proofs.Compositional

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

/-- Anti-Goodhart Dual-TCB Dominance: if project-owned Tier-1 ≤ 5% ex-vendor, then full-repo
    inclusive Tier-1 ≤ 5% automatically holds (`0` axioms). -/
theorem anti_goodhart_dual_tcb_dominance (tier1 owned vendor : Nat) :
    AntiGoodhartDualTcbSpec tier1 owned vendor := by
  intro h
  exact Nat.le_trans h (Nat.mul_le_mul_left 5 (Nat.le_add_right owned vendor))

/-- Canonical GCD-normalization bridge reusing `ConstellationCore.RatQ.mkNorm_eqv`. -/
theorem ratq_mkNorm_canonical_bridge (n : Int) (d : Nat) (hd : 0 < d) :
    RatQ.eqv (RatQ.mkNorm n d) (RatQ.mkQ n d hd) :=
  RatQ.mkNorm_eqv n d hd

/-- JSON LF-hygiene bridge reusing `ConstellationCore.WireJson.escapeJsonChars_noRawCrLf`. -/
theorem skillcert_wire_json_lf_hygiene (cs : List Char) :
    WireJson.noRawCrLfChars (WireJson.escapeJsonChars cs) = true :=
  WireJson.escapeJsonChars_noRawCrLf cs

/-- Five-Pillar Compositional Admission Safety Crown Theorem (`arXiv:2611.40028`):
    Simultaneously certifies:
    1. Anytime-valid paired betting with futility stopping obeys `P(admit_fut) ≤ α` (Prop. 1),
    2. Deployed level `min(α_t, α · q̂_k)` obeys BOTH e-LOND library cap and learned-schedule lineage cap (Prop. 3 + Thm. 10),
    3. Level-tuned geometric grid bet `λ_j = ρ^{j+1}/m_0` is strictly admissible for every `j` (Thm. 11),
    4. Constructive Gibbs' inequality `KL(π || q̂) ≥ 0` holds for the learned schedule (Thm. 7 + Thm. 10),
    5. Commit-reveal state machine preserves `CommitRevealSafetyInv` across all reachable states (Sec. 4.1, 4.4). -/
theorem skillcert_five_pillar_crown
    {N : Nat} (hN : 0 < N)
    {alpha eps gammaT m0 Lval : RatQ}
    {prevAdmissions b0 t0 k0 r0 j : Nat}
    {counts : Fin N → Nat} {kAttempt : Fin N}
    {t : BettingTree} (mask : RatQ → Bool)
    (logLaw : LogLaw) (pi : Fin N → RatQ)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat)
    (halpha0 : RatQ.le RatQ.zero alpha)
    (heps0 : RatQ.lt RatQ.zero eps) (heps1 : RatQ.le eps RatQ.one)
    (hm0Pos : RatQ.lt RatQ.zero m0) (hLPos : RatQ.lt RatQ.zero Lval)
    (hpiPos : ∀ i, RatQ.lt RatQ.zero (pi i))
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one)
    (htValid : ValidNullBettingTree alpha t)
    (hK0 : RatQ.eqv t.rootWealth RatQ.one) :
    let qHat := learnedSched N hN eps counts
    let dep := deployedLevel alpha gammaT (qHat kAttempt) prevAdmissions
    have hqPos : ∀ i, RatQ.lt RatQ.zero (qHat i) := fun i =>
      RatQ.lt_of_lt_of_le
        (thm10_learned_sched_ge_floor hN heps0 heps1 counts i).1
        (thm10_learned_sched_ge_floor hN heps0 heps1 counts i).2
    VilleAdmitBoundSpec alpha (treeAdmitProb (applyFutilityMask mask t)) ∧
    DeployedLevelCapSpec (elondLevel alpha gammaT prevAdmissions) (lineageLevel alpha (qHat kAttempt)) dep ∧
    LineageSpendingSpec alpha qHat ∧
    AdmissibleBetSpec (gridLam Lval m0 hLPos hm0Pos j) m0 ∧
    RatQ.le RatQ.zero (klLog logLaw pi qHat hpiPos hqPos) ∧
    (∀ s : RegistryState,
      Reachable (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1) s →
      CommitRevealSafetyInv b0 t0 k0 skillBytes secret salt theta beacon arm0 arm1 s) := by
  intro qHat dep hqPos
  refine ⟨prop1_futility_preserves_ville mask halpha0 htValid hK0,
          prop3_deployed_level_both_caps alpha gammaT (qHat kAttempt) prevAdmissions,
          thm10a_adversarial_counts_lineage_valid hN halpha0 heps0 heps1 counts,
          (thm11_gridLam_strictly_admissible hLPos hm0Pos j).2.2,
          ?_,
          commit_reveal_invariant_reachable b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1⟩
  exact gibbs_kl_nonneg logLaw pi qHat hpiPos hqPos
    ⟨fun i => RatQ.le_of_lt (hpiPos i),
     hpiSum,
     hqPos,
     RatQ.le_of_eqv (thm10_learned_sched_sum_one hN eps counts)⟩

/-- Combined adversarial witness, `RatInterval` containment, `CertComb` margin & `BugCert` certificate (`0` axioms). -/
theorem skillcert_all_witnesses_and_bugcerts :
    allSlotsPass allEightBugCertSlots = true ∧
    ebhAdmitCount (scMkQ 1 20) (List.replicate 16 (RatQ.ofInt 24) ++ List.replicate 4 RatQ.one) = 0 ∧
    RatQ.lt (scMkQ 42 100) (constResubFailProb (scMkQ 27 1000) 20) ∧
    RatInterval.checkContains (ratLogQInterval (RatQ.ofInt 2) (by decide)) (scMkQ 7 10) = true ∧
    CertComb.checkMargin (scMkQ 1 20) (constResubFailProb (scMkQ 27 1000) 20) (scMkQ 37 100) = true ∧
    CryptoPrim.digestEq CryptoPrim.nistAbcDigest CryptoPrim.nistAbcDigest = true :=
  ⟨bugcert_all_eight_slots_pass.1,
   remark2_concrete_m20_16crossed_admits_zero,
   prop5b_tightness_20_retries_exceeds_alpha.1,
   by decide,
   by decide,
   by decide⟩

/-- `RatInterval` + `CertComb` bridge: `checkContains` and `checkSubset` are sound for `thm7PriceQInterval`. -/
theorem skillcert_ratinterval_check_bridges (iv1 iv2 : QInterval) (x gap : RatQ)
    (hc : RatInterval.checkContains iv1 x = true)
    (hs : RatInterval.checkSubset iv1 iv2 = true)
    (hm : CertComb.checkMargin iv1.lo iv1.hi gap = true) :
    RatInterval.contains iv2 x ∧ RatQ.le (RatQ.add iv1.lo gap) iv1.hi :=
  ⟨RatInterval.contains_of_subset (RatInterval.checkSubset_sound iv1 iv2 hs)
     (RatInterval.checkContains_sound iv1 x hc),
   CertComb.checkMargin_sound iv1.lo iv1.hi gap hm⟩

/-- `BugCert.buggy_not_safe` point-refutation summary for W1–W8 (`0` axioms). -/
theorem skillcert_buggy_point_refutations :
    ¬ (buggyW1Safe witnessW1 = true) ∧
    ¬ (buggyW2Safe witnessW2 = true) ∧
    ¬ (buggyW3Safe witnessW3 = true) ∧
    ¬ (buggyW4Safe witnessW4 = true) ∧
    ¬ (buggyW5Safe witnessW5 = true) ∧
    ¬ (buggyW6Safe witnessW6 = true) ∧
    ¬ (buggyW7Safe witnessW7 = true) ∧
    ¬ (buggyW8Safe witnessW8 = true) :=
  ⟨buggy_not_safe buggyW1Safe witnessW1 (by decide),
   buggy_not_safe buggyW2Safe witnessW2 (by decide),
   buggy_not_safe buggyW3Safe witnessW3 (by decide),
   buggy_not_safe buggyW4Safe witnessW4 (by decide),
   buggy_not_safe buggyW5Safe witnessW5 (by decide),
   buggy_not_safe buggyW6Safe witnessW6 (by decide),
   buggy_not_safe buggyW7Safe witnessW7 (by decide),
   buggy_not_safe buggyW8Safe witnessW8 (by decide)⟩

end SkillCert.Proofs.Compositional
