/-
  SkillCert.Proofs.StoppedEBH — Pillar 2 Proofs: Remark 2 Impossibility (Stopped e-BH Collapse)
  Exact Rational Overshoot Ceilings, Universal `m_0` Boundary & Exact `δ = 0` Thresholds
  (`80%` PrPl c=1/2, `73%` PrPl c=3/4, `67%` aGRAPA c=1/2, `50%` Universal).
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Spec.BettingMartingale
import SkillCert.Spec.StoppedEBH
import SkillCert.Core

namespace SkillCert.Proofs.StoppedEBH

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open SkillCert.Core
open SkillCert.Spec

/-! ### Exact Stopped Wealth Overshoot Bounds (Remark 2, Appendix E) -/

theorem betFactor_le_overshoot {lam lamBar x m0 : RatQ}
    (hlam0 : RatQ.le RatQ.zero lam) (hlamCap : RatQ.le lam lamBar)
    (hx1 : RatQ.le x RatQ.one) (hm01 : RatQ.le m0 RatQ.one) :
    RatQ.le (betFactor lam x m0) (stoppedOvershootFactor lamBar m0) := by
  have hdiff : RatQ.le (RatQ.sub x m0) (RatQ.sub RatQ.one m0) :=
    RatQ.add_le_add hx1 (RatQ.le_refl (RatQ.neg m0))
  have h1m0 : RatQ.le RatQ.zero (RatQ.sub RatQ.one m0) :=
    (scSub_nonneg_iff m0 RatQ.one).mpr hm01
  have hstep1 : RatQ.le (RatQ.mul lam (RatQ.sub x m0)) (RatQ.mul lam (RatQ.sub RatQ.one m0)) :=
    RatQ.mul_le_mul_of_nonneg_left hdiff hlam0
  have hstep2 : RatQ.le (RatQ.mul lam (RatQ.sub RatQ.one m0)) (RatQ.mul lamBar (RatQ.sub RatQ.one m0)) :=
    RatQ.mul_le_mul_of_nonneg_right hlamCap h1m0
  exact RatQ.add_le_add (RatQ.le_refl RatQ.one) (RatQ.le_trans hstep1 hstep2)

/-- Remark 2 (Stopped Overshoot Bound): If `K_{τ-1} < 1/α` (`α · K_{τ-1} < 1`), `0 ≤ λ_τ ≤ λ_bar`,
    `0 ≤ X_τ ≤ 1`, `0 < α`, `0 < m_0 ≤ 1`, then `α · K_τ < 1 + λ_bar · (1 - m_0)` and
    `K_τ < (1 + λ_bar · (1 - m_0)) / α`. -/
theorem remark2_stopped_wealth_strict_ceiling
    {alpha kPrev lam lamBar x m0 : RatQ}
    (halpha : RatQ.lt RatQ.zero alpha)
    (hkPrev0 : RatQ.le RatQ.zero kPrev)
    (hkPrevLt : RatQ.lt (RatQ.mul alpha kPrev) RatQ.one)
    (hlam0 : RatQ.le RatQ.zero lam)
    (hlamCap : RatQ.le lam lamBar)
    (hx1 : RatQ.le x RatQ.one)
    (hm01 : RatQ.le m0 RatQ.one) :
    let kTau := RatQ.mul kPrev (betFactor lam x m0)
    RatQ.lt (RatQ.mul alpha kTau) (stoppedOvershootFactor lamBar m0) ∧
    RatQ.lt kTau (stoppedEValCeiling alpha lamBar m0 halpha) := by
  intro kTau
  have hfac := betFactor_le_overshoot hlam0 hlamCap hx1 hm01
  have hoverPos : RatQ.lt RatQ.zero (stoppedOvershootFactor lamBar m0) := by
    have hlamBar0 : RatQ.le RatQ.zero lamBar := RatQ.le_trans hlam0 hlamCap
    have h1m0 : RatQ.le RatQ.zero (RatQ.sub RatQ.one m0) :=
      (scSub_nonneg_iff m0 RatQ.one).mpr hm01
    have hmul : RatQ.le RatQ.zero (RatQ.mul lamBar (RatQ.sub RatQ.one m0)) :=
      RatQ.mul_nonneg hlamBar0 h1m0
    have h1 : RatQ.lt RatQ.zero RatQ.one := by decide
    have hle := scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero RatQ.one))
                  (RatQ.add_le_add (RatQ.le_refl RatQ.one) hmul)
    exact RatQ.lt_of_lt_of_le h1 hle
  have h1 : RatQ.le (RatQ.mul alpha kTau)
                    (RatQ.mul (RatQ.mul alpha kPrev) (stoppedOvershootFactor lamBar m0)) := by
    have haK : RatQ.le RatQ.zero (RatQ.mul alpha kPrev) :=
      RatQ.mul_nonneg (RatQ.le_of_lt halpha) hkPrev0
    have hmul := RatQ.mul_le_mul_of_nonneg_left hfac haK
    exact scLe_of_eqv_left (RatQ.eqv_symm (scMul_assoc alpha kPrev (betFactor lam x m0))) hmul
  have h2 : RatQ.lt (RatQ.mul (RatQ.mul alpha kPrev) (stoppedOvershootFactor lamBar m0))
                    (stoppedOvershootFactor lamBar m0) :=
    scLt_of_eqv_right (scMul_lt_mul_of_pos_right hkPrevLt hoverPos) (scOne_mul _)
  have hMain : RatQ.lt (RatQ.mul alpha kTau) (stoppedOvershootFactor lamBar m0) :=
    RatQ.lt_of_le_of_lt h1 h2
  refine ⟨hMain, ?_⟩
  have hdiv : RatQ.lt (RatQ.divPos (RatQ.mul alpha kTau) alpha halpha)
                      (RatQ.divPos (stoppedOvershootFactor lamBar m0) alpha halpha) := by
    -- Show kTau < (stoppedOvershootFactor / alpha) via multiplying by alpha > 0
    have hmul : RatQ.lt (RatQ.mul kTau alpha) (RatQ.mul (stoppedEValCeiling alpha lamBar m0 halpha) alpha) :=
      scLt_of_eqv_right
        (scLt_of_eqv_left (RatQ.mul_comm_eqv kTau alpha) hMain)
        (RatQ.eqv_symm (scDivPos_mul_cancel _ alpha halpha))
    -- Use positivity of alpha to transfer back
    have hL : RatQ.eqv (RatQ.divPos (RatQ.mul alpha kTau) alpha halpha) kTau := by
      apply RatQ.le_antisymm_eqv
      · rw [RatQ.divPos_le_iff _ alpha _ halpha]
        exact RatQ.le_of_eqv (RatQ.mul_comm_eqv alpha kTau)
      · rw [RatQ.le_divPos_iff _ alpha _ halpha]
        exact RatQ.le_of_eqv (RatQ.mul_comm_eqv kTau alpha)
    have hsubPos : RatQ.lt RatQ.zero (RatQ.sub (stoppedOvershootFactor lamBar m0) (RatQ.mul alpha kTau)) :=
      scSub_pos_of_lt hMain
    have hqPos := scDivPos_pos hsubPos halpha
    have hdiff : RatQ.eqv (RatQ.divPos (RatQ.sub (stoppedOvershootFactor lamBar m0) (RatQ.mul alpha kTau)) alpha halpha)
                          (RatQ.sub (stoppedEValCeiling alpha lamBar m0 halpha) kTau) := by
      have hA : RatQ.eqv (RatQ.mul (RatQ.sub (stoppedEValCeiling alpha lamBar m0 halpha) kTau) alpha)
                         (RatQ.sub (stoppedOvershootFactor lamBar m0) (RatQ.mul alpha kTau)) :=
        RatQ.eqv_trans (scSub_mul _ kTau alpha)
          (scEqv_sub_congr (scDivPos_mul_cancel _ alpha halpha) (RatQ.mul_comm_eqv kTau alpha))
      apply RatQ.le_antisymm_eqv
      · rw [RatQ.divPos_le_iff _ alpha _ halpha]; exact RatQ.le_of_eqv (RatQ.eqv_symm hA)
      · rw [RatQ.le_divPos_iff _ alpha _ halpha]; exact RatQ.le_of_eqv hA
    have hsub2 := scLt_of_eqv_right hqPos hdiff
    have hadd := RatQ.lt_add_of_pos_right kTau (RatQ.sub (stoppedEValCeiling alpha lamBar m0 halpha) kTau) hsub2
    have hcancel : RatQ.eqv (RatQ.add kTau (RatQ.sub (stoppedEValCeiling alpha lamBar m0 halpha) kTau))
                            (stoppedEValCeiling alpha lamBar m0 halpha) :=
      RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (scSub_add_cancel _ kTau)
    exact scLt_of_eqv_left hL (scLt_of_eqv_right hadd hcancel)
  have hL : RatQ.eqv (RatQ.divPos (RatQ.mul alpha kTau) alpha halpha) kTau := by
    apply RatQ.le_antisymm_eqv
    · rw [RatQ.divPos_le_iff _ alpha _ halpha]; exact RatQ.le_of_eqv (RatQ.mul_comm_eqv alpha kTau)
    · rw [RatQ.le_divPos_iff _ alpha _ halpha]; exact RatQ.le_of_eqv (RatQ.mul_comm_eqv kTau alpha)
  exact scLt_of_eqv_left (RatQ.eqv_symm hL) hdiv

/-- Universal admissible cap identity: at `λ_bar = 1/m_0`, `1 + (1/m_0)(1 - m_0) ≈ 1/m_0`. -/
theorem remark2_universal_overshoot_eqv {m0 : RatQ} (hm0 : RatQ.lt RatQ.zero m0) :
    RatQ.eqv (stoppedOvershootFactor (RatQ.divPos RatQ.one m0 hm0) m0)
             (RatQ.divPos RatQ.one m0 hm0) := by
  have h1 : RatQ.eqv (RatQ.mul (RatQ.divPos RatQ.one m0 hm0) (RatQ.sub RatQ.one m0))
                     (RatQ.sub (RatQ.divPos RatQ.one m0 hm0) RatQ.one) :=
    RatQ.eqv_trans (scMul_sub _ RatQ.one m0)
      (scEqv_sub_congr (scMul_one _) (scDivPos_mul_cancel RatQ.one m0 hm0))
  exact RatQ.eqv_trans
    (scEqv_add_congr (RatQ.eqv_refl RatQ.one) h1)
    (RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.one _) (scSub_add_cancel _ RatQ.one))

/-- Universal admissible cap strict bound: even at `λ_bar = 1/m_0`, `α · m_0 · K_τ < 1`. -/
theorem remark2_universal_cap_ceiling
    {alpha kPrev lam x m0 : RatQ}
    (halpha : RatQ.lt RatQ.zero alpha)
    (hm0 : RatQ.lt RatQ.zero m0)
    (hm01 : RatQ.le m0 RatQ.one)
    (hkPrev0 : RatQ.le RatQ.zero kPrev)
    (hkPrevLt : RatQ.lt (RatQ.mul alpha kPrev) RatQ.one)
    (hbet : AdmissibleBetSpec lam m0)
    (hx1 : RatQ.le x RatQ.one) :
    RatQ.lt (RatQ.mul (RatQ.mul alpha m0) (RatQ.mul kPrev (betFactor lam x m0))) RatQ.one := by
  have hlamCap : RatQ.le lam (RatQ.divPos RatQ.one m0 hm0) := by
    rw [RatQ.le_divPos_iff RatQ.one m0 lam hm0]
    exact hbet.2
  have hceil := (remark2_stopped_wealth_strict_ceiling halpha hkPrev0 hkPrevLt hbet.1 hlamCap hx1 hm01).1
  have hltDiv : RatQ.lt (RatQ.mul alpha (RatQ.mul kPrev (betFactor lam x m0)))
                        (RatQ.divPos RatQ.one m0 hm0) :=
    scLt_of_eqv_right hceil (remark2_universal_overshoot_eqv hm0)
  have hmul := scMul_lt_mul_of_pos_right hltDiv hm0
  have hR : RatQ.eqv (RatQ.mul (RatQ.divPos RatQ.one m0 hm0) m0) RatQ.one :=
    scDivPos_mul_cancel RatQ.one m0 hm0
  have hL : RatQ.eqv (RatQ.mul (RatQ.mul alpha m0) (RatQ.mul kPrev (betFactor lam x m0)))
                     (RatQ.mul (RatQ.mul alpha (RatQ.mul kPrev (betFactor lam x m0))) m0) :=
    RatQ.eqv_trans (scMul_assoc alpha m0 _)
      (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl alpha) (RatQ.mul_comm_eqv m0 _))
        (RatQ.eqv_symm (scMul_assoc alpha _ m0)))
  exact scLt_of_eqv_left hL (scLt_of_eqv_right hmul hR)

/-! ### Exact Stopped e-BH Collapse Theorem (Remark 2) -/

theorem remark2_ebh_clearing_zero_below_threshold
    {m k : Nat} {alpha lamBar m0 : RatQ} {es : List RatQ}
    (hk : 0 < k)
    (hAll : ∀ e, e ∈ es → RatQ.lt (RatQ.mul alpha e) (stoppedOvershootFactor lamBar m0))
    (hBelow : RatQ.le (RatQ.mul (RatQ.ofNat k) (stoppedOvershootFactor lamBar m0)) (RatQ.ofNat m)) :
    ebhCountClearing m k alpha es = 0 := by
  have hkPos : RatQ.lt RatQ.zero (RatQ.ofNat k) := by
    show (0 : Int) * 1 < (k : Int) * 1
    rw [Int.zero_mul, Int.mul_one]
    exact Int.natCast_pos.mpr hk
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have he := hAll e (List.Mem.head rest)
    have hlt1 : RatQ.lt (RatQ.mul (RatQ.ofNat k) (RatQ.mul alpha e))
                        (RatQ.mul (RatQ.ofNat k) (stoppedOvershootFactor lamBar m0)) :=
      scMul_lt_mul_of_pos_left he hkPos
    have hlt2 : RatQ.lt (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e) (RatQ.ofNat m) := by
      have hcomm : RatQ.eqv (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e)
                            (RatQ.mul (RatQ.ofNat k) (RatQ.mul alpha e)) :=
        RatQ.eqv_trans (scEqv_mul_congr (RatQ.mul_comm_eqv alpha (RatQ.ofNat k)) (RatQ.eqv_refl e))
          (scMul_assoc (RatQ.ofNat k) alpha e)
      exact RatQ.lt_of_lt_of_le (scLt_of_eqv_left hcomm hlt1) hBelow
    have hble : RatQ.bleRat (RatQ.ofNat m) (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e) = false := by
      apply bool_eq_false_of_not_true
      intro htrue
      have hle := (RatQ.bleRat_iff _ _).mp htrue
      have hcontra := RatQ.lt_of_lt_of_le hlt2 hle
      exact Int.lt_irrefl _ hcontra
    show (if RatQ.bleRat (RatQ.ofNat m) (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e) then 1 else 0) +
         ebhCountClearing m k alpha rest = 0
    rw [hble, ih (fun x hx => hAll x (List.Mem.tail e hx))]
    rfl

theorem remark2_ebh_cannot_admit_below_threshold
    {m k : Nat} {alpha lamBar m0 : RatQ} {es : List RatQ}
    (hk : 0 < k)
    (hAll : ∀ e, e ∈ es → RatQ.lt (RatQ.mul alpha e) (stoppedOvershootFactor lamBar m0))
    (hBelow : RatQ.le (RatQ.mul (RatQ.ofNat k) (stoppedOvershootFactor lamBar m0)) (RatQ.ofNat m)) :
    ebhCanAdmitK m k alpha es = false := by
  have h0 := remark2_ebh_clearing_zero_below_threshold hk hAll hBelow
  show (decide (0 < k) && decide (k ≤ ebhCountClearing m k alpha es)) = false
  rw [h0]
  have hnot : ¬ (k ≤ 0) := Nat.not_le_of_gt hk
  have hf : decide (k ≤ 0) = false := bool_eq_false_of_not_true (fun h => hnot (of_decide_eq_true h))
  rw [hf]
  cases decide (0 < k) <;> rfl

private theorem ebhAdmitCountAux_eq_zero_of_all_false {m : Nat} {alpha : RatQ} {es : List RatQ} :
    ∀ n : Nat, (∀ k, 0 < k → k ≤ n → ebhCanAdmitK m k alpha es = false) →
    ebhAdmitCountAux m alpha es n = 0
  | 0, _ => rfl
  | n + 1, hall => by
    show (if ebhCanAdmitK m (n + 1) alpha es then n + 1 else ebhAdmitCountAux m alpha es n) = 0
    rw [hall (n + 1) (Nat.zero_lt_succ n) (Nat.le_refl (n + 1))]
    exact ebhAdmitCountAux_eq_zero_of_all_false n (fun k hk hkn => hall k hk (Nat.le_succ_of_le hkn))

private theorem ebhAdmitCountAux_pos_implies_canAdmit {m : Nat} {alpha : RatQ} {es : List RatQ} :
    ∀ n : Nat, 0 < ebhAdmitCountAux m alpha es n →
    ebhCanAdmitK m (ebhAdmitCountAux m alpha es n) alpha es = true
  | 0, h => False.elim (Nat.not_lt_zero 0 h)
  | n + 1, h => by
    cases hc : ebhCanAdmitK m (n + 1) alpha es with
    | true =>
      have heq : ebhAdmitCountAux m alpha es (n + 1) = n + 1 := by
        show (if ebhCanAdmitK m (n + 1) alpha es then n + 1 else ebhAdmitCountAux m alpha es n) = n + 1
        rw [hc]; rfl
      rw [heq]; exact hc
    | false =>
      have heq : ebhAdmitCountAux m alpha es (n + 1) = ebhAdmitCountAux m alpha es n := by
        show (if ebhCanAdmitK m (n + 1) alpha es then n + 1 else ebhAdmitCountAux m alpha es n) = _
        rw [hc]; rfl
      rw [heq] at h ⊢
      exact ebhAdmitCountAux_pos_implies_canAdmit n h

/-- Remark 2 (Main Necessary Condition): If every stopped exam obeys `α · e_j < 1 + λ_bar (1 - m_0)`
    and e-BH admits `k > 0` exams out of `m`, then strictly more than `m / (1 + λ_bar (1 - m_0))`
    exams were admitted (`StoppedEBHThresholdSpec`). -/
theorem remark2_stopped_ebh_collapse
    {alpha lamBar m0 : RatQ} {es : List RatQ}
    (hAll : ∀ e, e ∈ es → RatQ.lt (RatQ.mul alpha e) (stoppedOvershootFactor lamBar m0))
    (hPos : 0 < ebhAdmitCount alpha es) :
    StoppedEBHThresholdSpec es.length (ebhAdmitCount alpha es) lamBar m0 := by
  have hcan := ebhAdmitCountAux_pos_implies_canAdmit es.length hPos
  -- By integer order dichotomy, either m < k * overshoot or k * overshoot ≤ m
  let lhs := RatQ.ofNat es.length
  let rhs := RatQ.mul (RatQ.ofNat (ebhAdmitCount alpha es)) (stoppedOvershootFactor lamBar m0)
  cases hdec : RatQ.bltRat lhs rhs with
  | true => exact (RatQ.bltRat_iff lhs rhs).mp hdec
  | false =>
    have hnotLt : ¬ RatQ.lt lhs rhs := fun hlt =>
      Bool.noConfusion (Eq.trans ((RatQ.bltRat_iff lhs rhs).mpr hlt).symm hdec)
    have hle : RatQ.le rhs lhs := Int.not_lt.mp hnotLt
    have hfalse := remark2_ebh_cannot_admit_below_threshold hPos hAll hle
    change ebhCanAdmitK es.length (ebhAdmitCount alpha es) alpha es = true at hcan
    rw [hfalse] at hcan
    exact Bool.noConfusion hcan

/-! ### Complete Collapse to 0 Admissions (Remark 2) -/

private theorem ebhCountClearing_le_crossed_pos
    (m k : Nat) (alpha : RatQ) (hk : 0 < k) (hkm : k ≤ m) :
    ∀ es : List RatQ,
      ebhCountClearing m k alpha es ≤
      (es.filter (fun e => RatQ.bleRat RatQ.one (RatQ.mul alpha e))).length
  | [] => Nat.le_refl 0
  | e :: rest => by
    have ih := ebhCountClearing_le_crossed_pos m k alpha hk hkm rest
    cases hcross : RatQ.bleRat RatQ.one (RatQ.mul alpha e) with
    | true =>
      have hfilt : ((e :: rest).filter (fun x => RatQ.bleRat RatQ.one (RatQ.mul alpha x))).length =
          (rest.filter (fun x => RatQ.bleRat RatQ.one (RatQ.mul alpha x))).length + 1 := by
        simp [List.filter, hcross]
      rw [hfilt]
      show (if RatQ.bleRat (RatQ.ofNat m) (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e) then 1 else 0) +
           ebhCountClearing m k alpha rest ≤ _
      cases RatQ.bleRat (RatQ.ofNat m) (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e) with
      | false =>
        change 0 + ebhCountClearing m k alpha rest ≤ _
        rw [Nat.zero_add]; exact Nat.le_succ_of_le ih
      | true =>
        change 1 + ebhCountClearing m k alpha rest ≤ _
        rw [Nat.add_comm 1 _]; exact Nat.add_le_add_right ih 1
    | false =>
      have hfilt : ((e :: rest).filter (fun x => RatQ.bleRat RatQ.one (RatQ.mul alpha x))).length =
          (rest.filter (fun x => RatQ.bleRat RatQ.one (RatQ.mul alpha x))).length := by
        simp [List.filter, hcross]
      rw [hfilt]
      have hlt1 : RatQ.lt (RatQ.mul alpha e) RatQ.one := by
        have hnot : ¬ RatQ.le RatQ.one (RatQ.mul alpha e) := fun h =>
          Bool.noConfusion (Eq.trans ((RatQ.bleRat_iff RatQ.one _).mpr h).symm hcross)
        exact Int.not_le.mp hnot
      have hkPos : RatQ.lt RatQ.zero (RatQ.ofNat k) := by
        show (0 : Int) * 1 < (k : Int) * 1
        rw [Int.zero_mul, Int.mul_one]
        exact Int.natCast_pos.mpr hk
      have hkmQ : RatQ.le (RatQ.ofNat k) (RatQ.ofNat m) := by
        show (k : Int) * 1 ≤ (m : Int) * 1
        rw [Int.mul_one, Int.mul_one]
        exact Int.ofNat_le.mpr hkm
      have hltK : RatQ.lt (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e) (RatQ.ofNat k) := by
        have hcomm : RatQ.eqv (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e)
                              (RatQ.mul (RatQ.ofNat k) (RatQ.mul alpha e)) :=
          RatQ.eqv_trans (scEqv_mul_congr (RatQ.mul_comm_eqv alpha (RatQ.ofNat k)) (RatQ.eqv_refl e))
            (scMul_assoc (RatQ.ofNat k) alpha e)
        exact scLt_of_eqv_left hcomm
          (scLt_of_eqv_right (scMul_lt_mul_of_pos_left hlt1 hkPos) (scMul_one (RatQ.ofNat k)))
      have hltM : RatQ.lt (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e) (RatQ.ofNat m) :=
        RatQ.lt_of_lt_of_le hltK hkmQ
      have hble : RatQ.bleRat (RatQ.ofNat m) (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e) = false := by
        apply bool_eq_false_of_not_true
        intro htr
        exact Int.lt_irrefl _ (RatQ.lt_of_lt_of_le hltM ((RatQ.bleRat_iff _ _).mp htr))
      show (if RatQ.bleRat (RatQ.ofNat m) (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e) then 1 else 0) +
           ebhCountClearing m k alpha rest ≤ _
      rw [hble]
      change 0 + ebhCountClearing m k alpha rest ≤ _
      rw [Nat.zero_add]
      exact ih

theorem remark2_ebh_admits_zero_when_crossings_le_bound
    {alpha lamBar m0 : RatQ} {es : List RatQ}
    (hlam0 : RatQ.le RatQ.zero lamBar) (hm01 : RatQ.le m0 RatQ.one)
    (hAll : ∀ e, e ∈ es → RatQ.lt (RatQ.mul alpha e) (stoppedOvershootFactor lamBar m0))
    (hCrossLe :
      RatQ.le (RatQ.mul (RatQ.ofNat (es.filter (fun e => RatQ.bleRat RatQ.one (RatQ.mul alpha e))).length)
                        (stoppedOvershootFactor lamBar m0))
              (RatQ.ofNat es.length)) :
    ebhAdmitCount alpha es = 0 := by
  let r := (es.filter (fun e => RatQ.bleRat RatQ.one (RatQ.mul alpha e))).length
  have hoverNonneg : RatQ.le RatQ.zero (stoppedOvershootFactor lamBar m0) := by
    have h1m0 : RatQ.le RatQ.zero (RatQ.sub RatQ.one m0) := (scSub_nonneg_iff m0 RatQ.one).mpr hm01
    have hmul : RatQ.le RatQ.zero (RatQ.mul lamBar (RatQ.sub RatQ.one m0)) := RatQ.mul_nonneg hlam0 h1m0
    have h1 : RatQ.le RatQ.zero RatQ.one := by decide
    exact scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero RatQ.zero)) (RatQ.add_le_add h1 hmul)
  apply ebhAdmitCountAux_eq_zero_of_all_false es.length
  intro k hk hkm
  by_cases hkr : k ≤ r
  · have hkrQ : RatQ.le (RatQ.ofNat k) (RatQ.ofNat r) := by
      show (k : Int) * 1 ≤ (r : Int) * 1
      rw [Int.mul_one, Int.mul_one]
      exact Int.ofNat_le.mpr hkr
    have hbelow := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hkrQ hoverNonneg) hCrossLe
    exact remark2_ebh_cannot_admit_below_threshold hk hAll hbelow
  · have hrlt : r < k := Nat.lt_of_not_ge hkr
    have hcnt := ebhCountClearing_le_crossed_pos es.length k alpha hk hkm es
    have hnot : ¬ (k ≤ ebhCountClearing es.length k alpha es) :=
      Nat.not_le_of_gt (Nat.lt_of_le_of_lt hcnt hrlt)
    show (decide (0 < k) && decide (k ≤ ebhCountClearing es.length k alpha es)) = false
    have hf : decide (k ≤ ebhCountClearing es.length k alpha es) = false :=
      bool_eq_false_of_not_true (fun h => hnot (of_decide_eq_true h))
    rw [hf]
    cases decide (0 < k) <;> rfl

/-! ### Exact Numerical Specializations at `δ = 0` (`m_0 = 1/2`, Remark 2) -/

/-- PrPl with cap `c = 1/2` at `δ = 0`: overshoot factor `5/4`, requiring `> 80%` crossings (`4m/5`). -/
theorem remark2_prpl_half_80pct :
    RatQ.eqv (stoppedOvershootFactor (scMkQ 1 2) (scMkQ 1 2)) (scMkQ 5 4) ∧
    checkStoppedEBHFeasible 20 16 (scMkQ 1 2) (scMkQ 1 2) = false ∧
    checkStoppedEBHFeasible 20 17 (scMkQ 1 2) (scMkQ 1 2) = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- PrPl with cap `c = 3/4` at `δ = 0`: overshoot factor `11/8`, requiring `> 72.73%` (`8m/11`, `73%`). -/
theorem remark2_prpl_3quarter_73pct :
    RatQ.eqv (stoppedOvershootFactor (scMkQ 3 4) (scMkQ 1 2)) (scMkQ 11 8) ∧
    checkStoppedEBHFeasible 11 8 (scMkQ 3 4) (scMkQ 1 2) = false ∧
    checkStoppedEBHFeasible 11 9 (scMkQ 3 4) (scMkQ 1 2) = true ∧
    checkStoppedEBHFeasible 100 72 (scMkQ 3 4) (scMkQ 1 2) = false ∧
    checkStoppedEBHFeasible 100 73 (scMkQ 3 4) (scMkQ 1 2) = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- aGRAPA with `c = 1/2` (`λ_bar = 1`) at `δ = 0`: overshoot factor `3/2`, requiring `> 66.67%` (`2m/3`, `67%`). -/
theorem remark2_agrapa_half_67pct :
    RatQ.eqv (stoppedOvershootFactor RatQ.one (scMkQ 1 2)) (scMkQ 3 2) ∧
    checkStoppedEBHFeasible 30 20 (RatQ.one) (scMkQ 1 2) = false ∧
    checkStoppedEBHFeasible 30 21 (RatQ.one) (scMkQ 1 2) = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- Universal admissible cap `λ_bar = 1/m_0 = 2` at `δ = 0`: overshoot factor `2`, requiring `> 50%` (`m/2`). -/
theorem remark2_universal_50pct :
    RatQ.eqv (stoppedOvershootFactor (RatQ.ofInt 2) (scMkQ 1 2)) (RatQ.ofInt 2) ∧
    checkStoppedEBHFeasible 20 10 (RatQ.ofInt 2) (scMkQ 1 2) = false ∧
    checkStoppedEBHFeasible 20 11 (RatQ.ofInt 2) (scMkQ 1 2) = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- Concrete stopped e-BH collapse instance: 16 of 20 exams crossed `1/α = 20` (all stopped at `24 < 25`),
    yet e-BH at `α = 1/20` admits **0** skills! -/
theorem remark2_concrete_m20_16crossed_admits_zero :
    ebhAdmitCount (scMkQ 1 20) (List.replicate 16 (RatQ.ofInt 24) ++ List.replicate 4 (RatQ.ofInt 1)) = 0 := by
  decide

end SkillCert.Proofs.StoppedEBH
