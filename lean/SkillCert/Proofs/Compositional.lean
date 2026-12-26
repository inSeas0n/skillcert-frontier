/-
  SkillCert.Proofs.Compositional — 5-Pillar Compositional Safety Crown (100% Carrier-Free &
  Constructively Inhabited), Anti-Goodhart Dual-TCB, `ConstellationCore.RatQ.mkNorm` Canonical
  Bridge & `WireJson` LF Hygiene (`arXiv:2611.40028`).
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

/-- Five-Pillar Compositional Admission Safety Crown Theorem (`arXiv:2611.40028`, 100% carrier-free
    and constructively inhabited — zero `LogLaw` assumption required):
    Simultaneously certifies:
    1. Anytime-valid paired betting with futility stopping obeys `P(admit_fut) ≤ α` (Prop. 1),
    2. Deployed level `min(α_t, α · q̂_k)` obeys BOTH e-LOND library cap and learned-schedule lineage cap (Prop. 3 + Thm. 10),
    3. Learned Laplace schedule `q̂` sums identically to `1` and satisfies `LineageSpendingSpec α q̂` under arbitrary/adversarial counts (Thm. 10(a)),
    4. Level-tuned geometric grid bet `λ_j = ρ^{j+1}/m_0` is strictly admissible for every `j` (Thm. 11),
    5. Constructive rational Gibbs tangent bracket `0 ≤ klTangentLo π q̂ ≤ klTangentHi π q̂` (`GibbsKLNonnegSpec`) and Eq. (4) `QInterval` price enclosure hold (Thm. 7 + Thm. 10),
    6. Commit-reveal state machine preserves `CommitRevealSafetyInv` across all reachable states (Sec. 4.1, 4.4). -/
theorem skillcert_five_pillar_crown
    {N : Nat} (hN : 0 < N)
    {alpha eps gammaT m0 Lval lBar logInvM0 : RatQ}
    {prevAdmissions b0 t0 k0 r0 j : Nat}
    {counts : Fin N → Nat} {kAttempt : Fin N}
    {t : BettingTree} (mask : RatQ → Bool)
    (pi : Fin N → RatQ)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat)
    (halpha0 : RatQ.le RatQ.zero alpha)
    (heps0 : RatQ.lt RatQ.zero eps) (heps1 : RatQ.le eps RatQ.one)
    (hm0Pos : RatQ.lt RatQ.zero m0) (hLPos : RatQ.lt RatQ.zero Lval)
    (hM0Nonneg : RatQ.le RatQ.zero logInvM0)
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
    (RatQ.le RatQ.zero (klTangentLo pi qHat) ∧
      RatQ.le (klTangentLo pi qHat) (klTangentHi pi qHat hqPos) ∧
      ResubmissionPriceSpec lBar (thm7PriceQInterval lBar logInvM0 hM0Nonneg)) ∧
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
  refine ⟨?_, (RatInterval.contains_lo (klTangentQInterval pi qHat hpiPos hqPos)).2,
          thm7_rat_price_enclosure lBar logInvM0 lBar hM0Nonneg (RatQ.le_refl lBar)
            (RatInterval.contains_lo (thm7PriceQInterval lBar logInvM0 hM0Nonneg)).2⟩
  exact klTangentLo_gibbs_nonneg pi qHat
    ⟨fun i => RatQ.le_of_lt (hpiPos i),
     hpiSum,
     hqPos,
     RatQ.le_of_eqv (thm10_learned_sched_sum_one hN eps counts)⟩

/-- Constructive Inhabitation Witness for `skillcert_five_pillar_crown`:
    Explicitly instantiates every hypothesis of `skillcert_five_pillar_crown` on concrete finite
    inputs (`N = 2`, `α = 1/20`, `ε = 1/10`, `m_0 = 1/2`, `L = 5`, `counts = (3, 1)`, `π = (1/2, 1/2)`),
    machine-proving that the crown theorem's hypotheses are constructively inhabited and non-vacuous! -/
theorem skillcert_five_pillar_crown_inhabited_witness :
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
      CommitRevealSafetyInv 10 0 0 [0x61] [0x62] [0x63] [0x64] [0x65] [0x66] [0x67] s) := by
  have hN : 0 < 2 := by decide
  have halpha0 : RatQ.le RatQ.zero (scMkQ 1 20) := by decide
  have heps0 : RatQ.lt RatQ.zero (scMkQ 1 10) := by decide
  have heps1 : RatQ.le (scMkQ 1 10) RatQ.one := by decide
  have hm0Pos : RatQ.lt RatQ.zero (scMkQ 1 2) := by decide
  have hLPos : RatQ.lt RatQ.zero (RatQ.ofInt 5) := by decide
  have hM0Nonneg : RatQ.le RatQ.zero (scMkQ 7 10) := by decide
  have hpiPos : ∀ _ : Fin 2, RatQ.lt RatQ.zero (scMkQ 1 2) := fun _ => by decide
  have hpiSum : RatQ.eqv (sumFinRatQ (fun _ : Fin 2 => scMkQ 1 2)) RatQ.one := by decide
  have htValid : ValidNullBettingTree (scMkQ 1 20) (BettingTree.stop RatQ.one false false) :=
    ValidNullBettingTree.stop (by decide) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
  have hK0 : RatQ.eqv (BettingTree.stop RatQ.one false false).rootWealth RatQ.one := by decide
  exact skillcert_five_pillar_crown hN
    (alpha := scMkQ 1 20) (eps := scMkQ 1 10) (gammaT := scMkQ 1 5)
    (m0 := scMkQ 1 2) (Lval := RatQ.ofInt 5) (lBar := RatQ.ofInt 3) (logInvM0 := scMkQ 7 10)
    (prevAdmissions := 0) (b0 := 10) (t0 := 0) (k0 := 0) (r0 := 0) (j := 0)
    (counts := fun i => if i.val = 0 then 3 else 1) (kAttempt := ⟨0, by decide⟩)
    (t := BettingTree.stop RatQ.one false false) (fun _ => false)
    (fun _ => scMkQ 1 2)
    [0x61] [0x62] [0x63] [0x64] [0x65] [0x66] [0x67]
    halpha0 heps0 heps1 hm0Pos hLPos hM0Nonneg hpiPos hpiSum htValid hK0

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
