/-
  SkillCert.Proofs.LineageELond — Pillar 3 Proofs: Lineage α-Spending Union Bound (Prop. 3, Prop. 5),
  Resubmission Blowup Tightness, Online e-LOND Simultaneous Cap, One-Line FDR Bound & Predictability.
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Spec.LineageELond
import SkillCert.Core

namespace SkillCert.Proofs.LineageELond

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open SkillCert.Core
open SkillCert.Spec

/-! ### Lineage α-Spending Union Bound & Product-to-Sum Inequality (Props. 3, 5) -/

theorem prop3_lineage_spending_sum_le_alpha {n : Nat} {alpha : RatQ} {q : Fin n → RatQ}
    (halpha : RatQ.le RatQ.zero alpha)
    (hqNonneg : ∀ i, RatQ.le RatQ.zero (q i))
    (hqSum : RatQ.le (sumFinRatQ q) RatQ.one) :
    LineageSpendingSpec alpha q := by
  refine ⟨hqNonneg, hqSum, ?_⟩
  have hmul := RatQ.mul_le_mul_of_nonneg_left hqSum halpha
  exact scLe_of_eqv_right
    (scLe_of_eqv_left (scSumFinRatQ_mul_left alpha q) hmul)
    (scMul_one alpha)

theorem prop5a_survival_prod_bounds {n : Nat} {a : Fin n → RatQ}
    (ha : ∀ i, RatQ.le RatQ.zero (a i) ∧ RatQ.le (a i) RatQ.one) :
    RatQ.le RatQ.zero (survivalProd a) ∧ RatQ.le (survivalProd a) RatQ.one := by
  induction n with
  | zero => exact ⟨by show RatQ.le RatQ.zero RatQ.one; decide, RatQ.le_refl RatQ.one⟩
  | succ k ih =>
    have hsub := ih (fun i => ha ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast := ha ⟨k, Nat.lt_succ_self k⟩
    have h1a0 : RatQ.le RatQ.zero (RatQ.sub RatQ.one (a ⟨k, Nat.lt_succ_self k⟩)) :=
      (scSub_nonneg_iff _ RatQ.one).mpr hlast.2
    have h1a1 : RatQ.le (RatQ.sub RatQ.one (a ⟨k, Nat.lt_succ_self k⟩)) RatQ.one := by
      have hneg : RatQ.le (RatQ.neg (a ⟨k, Nat.lt_succ_self k⟩)) RatQ.zero := by
        have h := RatQ.neg_le_neg hlast.1
        have hz : RatQ.eqv (RatQ.neg RatQ.zero) RatQ.zero := by decide
        exact scLe_of_eqv_right h hz
      exact scLe_of_eqv_right (RatQ.add_le_add (RatQ.le_refl RatQ.one) hneg) (scAdd_zero RatQ.one)
    refine ⟨RatQ.mul_nonneg hsub.1 h1a0, ?_⟩
    exact RatQ.le_trans
      (scLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_right hsub.2 h1a0) (scOne_mul _))
      h1a1

/-- Proposition 5(a) exact rational product-to-sum inequality:
    `1 - ∏_{k=1}^n (1 - a_k) ≤ ∑_{k=1}^n a_k` for all `a_k ∈ [0, 1]`. -/
theorem prop5a_product_le_sum {n : Nat} {a : Fin n → RatQ}
    (ha : ∀ i, RatQ.le RatQ.zero (a i) ∧ RatQ.le (a i) RatQ.one) :
    RatQ.le (lineageFailProb a) (sumFinRatQ a) := by
  induction n with
  | zero =>
    show RatQ.le (RatQ.sub RatQ.one RatQ.one) RatQ.zero
    exact RatQ.le_of_eqv (scSub_self RatQ.one)
  | succ k ih =>
    let aPre : Fin k → RatQ := fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let ak := a ⟨k, Nat.lt_succ_self k⟩
    have hpreBounds := prop5a_survival_prod_bounds (fun i => ha ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hih := ih (fun i => ha ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast := ha ⟨k, Nat.lt_succ_self k⟩
    -- Algebraic identity: 1 - P * (1 - ak) ≈ (1 - P) + P * ak
    have hid : RatQ.eqv (RatQ.sub RatQ.one (RatQ.mul (survivalProd aPre) (RatQ.sub RatQ.one ak)))
                        (RatQ.add (RatQ.sub RatQ.one (survivalProd aPre)) (RatQ.mul (survivalProd aPre) ak)) := by
      have s1 : RatQ.eqv (RatQ.mul (survivalProd aPre) (RatQ.sub RatQ.one ak))
                         (RatQ.sub (survivalProd aPre) (RatQ.mul (survivalProd aPre) ak)) :=
        RatQ.eqv_trans (scMul_sub _ RatQ.one ak) (scEqv_sub_congr (scMul_one _) (RatQ.eqv_refl _))
      have s2 : RatQ.eqv (RatQ.neg (RatQ.sub (survivalProd aPre) (RatQ.mul (survivalProd aPre) ak)))
                         (RatQ.add (RatQ.neg (survivalProd aPre)) (RatQ.mul (survivalProd aPre) ak)) := by
        have hna := scNeg_add (survivalProd aPre) (RatQ.neg (RatQ.mul (survivalProd aPre) ak))
        rw [scNeg_neg] at hna
        exact hna
      exact RatQ.eqv_trans (scEqv_sub_congr (RatQ.eqv_refl RatQ.one) s1)
        (RatQ.eqv_trans (scEqv_add_congr (RatQ.eqv_refl RatQ.one) s2)
          (RatQ.eqv_symm (scAdd_assoc RatQ.one (RatQ.neg (survivalProd aPre)) _)))
    have hterm : RatQ.le (RatQ.mul (survivalProd aPre) ak) ak :=
      scLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_right hpreBounds.2 hlast.1) (scOne_mul ak)
    exact scLe_of_eqv_left hid (RatQ.add_le_add hih hterm)

/-- Proposition 5(a) + Prop. 3 combined: spending `a_k = α · q_k` caps cumulative null admission at `α`. -/
theorem prop5a_lineage_union_bound {n : Nat} {alpha : RatQ} {q : Fin n → RatQ}
    (halpha0 : RatQ.le RatQ.zero alpha) (halpha1 : RatQ.le alpha RatQ.one)
    (hqNonneg : ∀ i, RatQ.le RatQ.zero (q i))
    (hqLe1 : ∀ i, RatQ.le (q i) RatQ.one)
    (hqSum : RatQ.le (sumFinRatQ q) RatQ.one) :
    RatQ.le (lineageFailProb (fun i => lineageLevel alpha (q i))) alpha := by
  have ha : ∀ i, RatQ.le RatQ.zero (lineageLevel alpha (q i)) ∧ RatQ.le (lineageLevel alpha (q i)) RatQ.one := by
    intro i
    refine ⟨RatQ.mul_nonneg halpha0 (hqNonneg i), ?_⟩
    exact RatQ.le_trans
      (scLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_left (hqLe1 i) halpha0) (scMul_one alpha))
      halpha1
  have hspend := (prop3_lineage_spending_sum_le_alpha halpha0 hqNonneg hqSum).2.2
  exact RatQ.le_trans (prop5a_product_le_sum ha) hspend

/-! ### Proposition 5(b): Resubmission Blowup Tightness -/

theorem prop5b_const_resub_strict_mono {sigma : RatQ}
    (hs0 : RatQ.lt RatQ.zero sigma) (hs1 : RatQ.lt sigma RatQ.one) (k : Nat) :
    RatQ.lt (constResubFailProb sigma k) (constResubFailProb sigma (k + 1)) := by
  have h1sPos : RatQ.lt RatQ.zero (RatQ.sub RatQ.one sigma) := scSub_pos_of_lt hs1
  have h1sLt1 : RatQ.lt (RatQ.sub RatQ.one sigma) RatQ.one := by
    have hadd := RatQ.lt_add_of_pos_right (RatQ.sub RatQ.one sigma) sigma hs0
    exact scLt_of_eqv_right hadd (scSub_add_cancel RatQ.one sigma)
  have hpowPos : RatQ.lt RatQ.zero (scPow (RatQ.sub RatQ.one sigma) k) := scPow_pos h1sPos k
  have hpowLt : RatQ.lt (scPow (RatQ.sub RatQ.one sigma) (k + 1)) (scPow (RatQ.sub RatQ.one sigma) k) :=
    scLt_of_eqv_right (scMul_lt_mul_of_pos_right h1sLt1 hpowPos) (scOne_mul _)
  have hgapPos : RatQ.lt RatQ.zero (RatQ.sub (scPow (RatQ.sub RatQ.one sigma) k)
                                             (scPow (RatQ.sub RatQ.one sigma) (k + 1))) :=
    scSub_pos_of_lt hpowLt
  have hadd := RatQ.lt_add_of_pos_right (constResubFailProb sigma k)
                 (RatQ.sub (scPow (RatQ.sub RatQ.one sigma) k) (scPow (RatQ.sub RatQ.one sigma) (k + 1))) hgapPos
  have hr : RatQ.eqv (RatQ.add (RatQ.sub RatQ.one (scPow (RatQ.sub RatQ.one sigma) k))
                               (RatQ.sub (scPow (RatQ.sub RatQ.one sigma) k)
                                         (scPow (RatQ.sub RatQ.one sigma) (k + 1))))
                     (constResubFailProb sigma (k + 1)) := by
    let pk := scPow (RatQ.sub RatQ.one sigma) k
    let pk1 := scPow (RatQ.sub RatQ.one sigma) (k + 1)
    have s1 := scAdd_assoc RatQ.one (RatQ.neg pk) (RatQ.sub pk pk1)
    have s2 : RatQ.eqv (RatQ.add (RatQ.neg pk) (RatQ.sub pk pk1)) (RatQ.neg pk1) :=
      RatQ.eqv_trans (RatQ.eqv_symm (scAdd_assoc (RatQ.neg pk) pk (RatQ.neg pk1)))
        (RatQ.eqv_trans (scEqv_add_congr
          (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg pk) pk) (scAdd_neg_self pk)) (RatQ.eqv_refl (RatQ.neg pk1)))
          (scZero_add (RatQ.neg pk1)))
    exact RatQ.eqv_trans s1 (scEqv_add_congr (RatQ.eqv_refl RatQ.one) s2)
  exact scLt_of_eqv_right hadd hr

/-- Exact rational Prop. 5(b) tightness witness (paper Sec. 5 & 7.4):
    20 retries at `σ = 27/1000` give `1 - (973/1000)^20 > 42/100 > 1/20 = α`,
    and 20 retries at `σ = 1/20` give `1 - (19/20)^20 > 64/100 > 1/20 = α`. -/
theorem prop5b_tightness_20_retries_exceeds_alpha :
    RatQ.lt (scMkQ 42 100) (constResubFailProb (scMkQ 27 1000) 20) ∧
    RatQ.lt (scMkQ 64 100) (constResubFailProb (scMkQ 1 20) 20) ∧
    RatQ.lt (scMkQ 1 20) (constResubFailProb (scMkQ 27 1000) 20) := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### Online e-LOND Simultaneous Cap, One-Line FDR Proof & Predictability (Sec. 4.3, Appendix E) -/

/-- Proposition 3: Deployed level `α̃_{t,k} = min(α_t, α · γ_k^{lin})` satisfies BOTH
    the library e-LOND cap and the per-lineage spending cap simultaneously. -/
theorem prop3_deployed_level_both_caps (alpha gammaT gammaLinK : RatQ) (prevAdmissions : Nat) :
    DeployedLevelCapSpec
      (elondLevel alpha gammaT prevAdmissions)
      (lineageLevel alpha gammaLinK)
      (deployedLevel alpha gammaT gammaLinK prevAdmissions) :=
  ⟨RatQ.minQ_le_left _ _, RatQ.minQ_le_right _ _⟩

theorem elond_level_nonneg {alpha gammaT : RatQ} (prevAdmissions : Nat)
    (halpha : RatQ.le RatQ.zero alpha) (hgamma : RatQ.le RatQ.zero gammaT) :
    RatQ.le RatQ.zero (elondLevel alpha gammaT prevAdmissions) := by
  have hR : RatQ.le RatQ.zero (RatQ.ofNat (prevAdmissions + 1)) := by
    show (0 : Int) * 1 ≤ ((prevAdmissions + 1 : Nat) : Int) * 1
    rw [Int.zero_mul, Int.mul_one]
    exact Int.natCast_nonneg _
  exact RatQ.mul_nonneg (RatQ.mul_nonneg halpha hgamma) hR

/-- Using fewer earlier admissions (e.g., window-start count `R_win ≤ R_{t-1}`) strictly lowers
    or preserves `α_t`, maintaining predictable e-LOND validity (Appendix E). -/
theorem elond_level_mono_admissions {alpha gammaT : RatQ} {r1 r2 : Nat}
    (halpha : RatQ.le RatQ.zero alpha) (hgamma : RatQ.le RatQ.zero gammaT) (hr : r1 ≤ r2) :
    RatQ.le (elondLevel alpha gammaT r1) (elondLevel alpha gammaT r2) := by
  have hrQ : RatQ.le (RatQ.ofNat (r1 + 1)) (RatQ.ofNat (r2 + 1)) := by
    show ((r1 + 1 : Nat) : Int) * 1 ≤ ((r2 + 1 : Nat) : Int) * 1
    rw [Int.mul_one, Int.mul_one]
    exact Int.ofNat_le.mpr (Nat.add_le_add_right hr 1)
  exact RatQ.mul_le_mul_of_nonneg_left hrQ (RatQ.mul_nonneg halpha hgamma)

/-- Appendix E One-Line e-LOND FDR Bound:
    For any deployed predictable level `α'_t ≤ α · γ_t · (R_{t-1} + 1)`, total admissions
    `R ≥ R_{t-1} + 1`, nonnegative stopped e-value `e_t ≥ 0`, and threshold-sound admission
    (`admitted → 1 ≤ α'_t · e_t`), we have `1{admitted} / R ≤ α · γ_t · e_t`. -/
theorem elond_fdr_one_line_step
    {alpha gammaT alphaPrime eVal : RatQ} {prevAdmissions totalAdmit : Nat}
    {admitted : Bool} (hR : 0 < totalAdmit)
    (halpha : RatQ.le RatQ.zero alpha) (hgamma : RatQ.le RatQ.zero gammaT)
    (heNonneg : RatQ.le RatQ.zero eVal)
    (hCap : RatQ.le alphaPrime (elondLevel alpha gammaT prevAdmissions))
    (hRge : prevAdmissions + 1 ≤ totalAdmit)
    (hThresh : admitted = true → RatQ.le RatQ.one (RatQ.mul alphaPrime eVal)) :
    RatQ.le (examFdpTerm admitted totalAdmit hR) (RatQ.mul (RatQ.mul alpha gammaT) eVal) := by
  cases admitted with
  | false =>
    show RatQ.le RatQ.zero (RatQ.mul (RatQ.mul alpha gammaT) eVal)
    exact RatQ.mul_nonneg (RatQ.mul_nonneg halpha hgamma) heNonneg
  | true =>
    have hRpos : RatQ.lt RatQ.zero (RatQ.ofNat totalAdmit) := by
      show (0 : Int) * 1 < (totalAdmit : Int) * 1
      rw [Int.zero_mul, Int.mul_one]
      exact Int.natCast_pos.mpr hR
    have hPrevPos : RatQ.lt RatQ.zero (RatQ.ofNat (prevAdmissions + 1)) := by
      show (0 : Int) * 1 < ((prevAdmissions + 1 : Nat) : Int) * 1
      rw [Int.zero_mul, Int.mul_one]
      exact Int.natCast_pos.mpr (Nat.zero_lt_succ prevAdmissions)
    have hRle : RatQ.le (RatQ.ofNat (prevAdmissions + 1)) (RatQ.ofNat totalAdmit) := by
      show ((prevAdmissions + 1 : Nat) : Int) * 1 ≤ (totalAdmit : Int) * 1
      rw [Int.mul_one, Int.mul_one]
      exact Int.ofNat_le.mpr hRge
    show RatQ.le (RatQ.divPos RatQ.one (RatQ.ofNat totalAdmit) hRpos)
                 (RatQ.mul (RatQ.mul alpha gammaT) eVal)
    rw [RatQ.divPos_le_iff RatQ.one (RatQ.ofNat totalAdmit) _ hRpos]
    have h1 : RatQ.le RatQ.one (RatQ.mul alphaPrime eVal) := hThresh rfl
    have h2 : RatQ.le (RatQ.mul alphaPrime eVal)
                      (RatQ.mul (elondLevel alpha gammaT prevAdmissions) eVal) :=
      RatQ.mul_le_mul_of_nonneg_right hCap heNonneg
    have h3 : RatQ.le (RatQ.mul (RatQ.mul (RatQ.mul alpha gammaT) eVal) (RatQ.ofNat (prevAdmissions + 1)))
                      (RatQ.mul (RatQ.mul (RatQ.mul alpha gammaT) eVal) (RatQ.ofNat totalAdmit)) :=
      RatQ.mul_le_mul_of_nonneg_left hRle (RatQ.mul_nonneg (RatQ.mul_nonneg halpha hgamma) heNonneg)
    have hcomm : RatQ.eqv (RatQ.mul (elondLevel alpha gammaT prevAdmissions) eVal)
                          (RatQ.mul (RatQ.mul (RatQ.mul alpha gammaT) eVal) (RatQ.ofNat (prevAdmissions + 1))) :=
      RatQ.eqv_trans (scMul_assoc (RatQ.mul alpha gammaT) (RatQ.ofNat (prevAdmissions + 1)) eVal)
        (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl _) (RatQ.mul_comm_eqv _ eVal))
          (RatQ.eqv_symm (scMul_assoc (RatQ.mul alpha gammaT) eVal _)))
    exact RatQ.le_trans (RatQ.le_trans h1 h2) (scLe_of_eqv_left hcomm h3)

/-- Summing e-LOND expected FDP contributions over `T` exams with `E[e_t] ≤ 1` and `∑ γ_t ≤ 1`
    yields library-wide `FDR ≤ α` under arbitrary dependence (Proposition 3, Xu & Ramdas 2024). -/
theorem elond_fdr_sum_bound {T : Nat} {alpha : RatQ} {gamma expE : Fin T → RatQ}
    (halpha : RatQ.le RatQ.zero alpha)
    (hgammaNonneg : ∀ t, RatQ.le RatQ.zero (gamma t))
    (hgammaSum : RatQ.le (sumFinRatQ gamma) RatQ.one)
    (heVal : ∀ t, RatQ.le (expE t) RatQ.one) :
    RatQ.le (sumFinRatQ (fun t => RatQ.mul (RatQ.mul alpha (gamma t)) (expE t))) alpha := by
  have hterm : ∀ t, RatQ.le (RatQ.mul (RatQ.mul alpha (gamma t)) (expE t)) (RatQ.mul alpha (gamma t)) := by
    intro t
    exact scLe_of_eqv_right
      (RatQ.mul_le_mul_of_nonneg_left (heVal t) (RatQ.mul_nonneg halpha (hgammaNonneg t)))
      (scMul_one _)
  have hsum1 := scSumFinRatQ_le_sum hterm
  have hsum2 := (prop3_lineage_spending_sum_le_alpha halpha hgammaNonneg hgammaSum).2.2
  exact RatQ.le_trans hsum1 hsum2

/-- Anti-peeking predictability invariance: modifying any future outcomes appended after `tPrev`
    leaves `predictableElondLevel` bit-for-bit identical! -/
theorem elond_predictable_level_invariant_to_future
    (alpha gammaT : RatQ) (prefixHist future1 future2 : List Bool) :
    predictableElondLevel alpha gammaT prefixHist.length (prefixHist ++ future1) =
    predictableElondLevel alpha gammaT prefixHist.length (prefixHist ++ future2) := by
  have h1 : (prefixHist ++ future1).take prefixHist.length = prefixHist := by simp
  have h2 : (prefixHist ++ future2).take prefixHist.length = prefixHist := by simp
  show elondLevel alpha gammaT (countTrue ((prefixHist ++ future1).take prefixHist.length)) =
       elondLevel alpha gammaT (countTrue ((prefixHist ++ future2).take prefixHist.length))
  rw [h1, h2]

theorem checkLineageSchedule_sound (qs : List RatQ) (h : checkLineageSchedule qs = true) :
    (∀ q, q ∈ qs → RatQ.le RatQ.zero q) ∧ RatQ.le (scSumList qs) RatQ.one := by
  have hall := bool_and_left h
  have hsum := bool_and_right h
  refine ⟨?_, (RatQ.bleRat_iff _ _).mp hsum⟩
  intro q hq
  have hmem := checkAll_sound (fun x => RatQ.bleRat RatQ.zero x) qs hall q hq
  exact (RatQ.bleRat_iff RatQ.zero q).mp hmem

end SkillCert.Proofs.LineageELond
