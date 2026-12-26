/-
  SkillCert.Proofs.BettingMartingale — Pillar 1 Proofs: Paired-Arm Score Transform,
  Betting Nonnegativity, Exact Discrete Supermartingale, Finite-Horizon Ville Inequality,
  Futility Monotonicity & Constructive Stale-Baseline Failure (Prop. 1, Sec. 4.2).
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Spec.BettingMartingale
import SkillCert.Core

namespace SkillCert.Proofs.BettingMartingale

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open SkillCert.Core
open SkillCert.Spec

/-! ### Paired-Arm Score Transform & Admissible Bets -/

private theorem scHalf_le_half {a b : RatQ} (h : RatQ.le a b) :
    RatQ.le (RatQ.half a) (RatQ.half b) := by
  show a.num * ((2 * b.den : Nat) : Int) ≤ b.num * ((2 * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have h2 : (0 : Int) ≤ ((2 : Nat) : Int) := by decide
  have h1 := RatQ.int_mul_le_mul_of_nonneg_left h h2
  rw [Int.mul_left_comm ((2 : Nat) : Int) a.num (b.den : Int),
      Int.mul_left_comm ((2 : Nat) : Int) b.num (a.den : Int)] at h1
  exact h1

private theorem half_lt_half {a b : RatQ} (h : RatQ.lt a b) :
    RatQ.lt (RatQ.half a) (RatQ.half b) := by
  show a.num * ((2 * b.den : Nat) : Int) < b.num * ((2 * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hpos : (0 : Int) < ((2 : Nat) : Int) := by decide
  have hsub : (0 : Int) < b.num * (a.den : Int) - a.num * (b.den : Int) := Int.sub_pos.mpr h
  have hprod := RatQ.int_mul_pos hpos hsub
  rw [Int.mul_sub,
      Int.mul_left_comm ((2 : Nat) : Int) b.num (a.den : Int),
      Int.mul_left_comm ((2 : Nat) : Int) a.num (b.den : Int)] at hprod
  exact Int.sub_pos.mp hprod

theorem paired_score_transform_sound {d delta : RatQ}
    (hdLo : RatQ.le (RatQ.neg RatQ.one) d) (hdHi : RatQ.le d RatQ.one)
    (hdelLo : RatQ.lt (RatQ.neg RatQ.one) delta) (hdelHi : RatQ.lt delta RatQ.one) :
    PairedScoreSpec d (scoreX d) delta (nullM0 delta) := by
  refine ⟨RatQ.eqv_refl _, RatQ.eqv_refl _, ?_, ?_, ?_, ?_⟩
  · have h0 : RatQ.le RatQ.zero (RatQ.add d RatQ.one) := by
      have h := RatQ.add_le_add hdLo (RatQ.le_refl RatQ.one)
      have hzero : RatQ.eqv (RatQ.add (RatQ.neg RatQ.one) RatQ.one) RatQ.zero :=
        RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (scAdd_neg_self RatQ.one)
      exact scLe_of_eqv_left (RatQ.eqv_symm hzero) h
    exact RatQ.half_nonneg h0
  · have h2 : RatQ.le (RatQ.add d RatQ.one) (RatQ.add RatQ.one RatQ.one) :=
      RatQ.add_le_add hdHi (RatQ.le_refl RatQ.one)
    have hhalf2 : RatQ.eqv (RatQ.half (RatQ.add RatQ.one RatQ.one)) RatQ.one := by decide
    exact scLe_of_eqv_right (scHalf_le_half h2) hhalf2
  · have h0 : RatQ.lt RatQ.zero (RatQ.add RatQ.one delta) := by
      have hsub : RatQ.lt (RatQ.add RatQ.one (RatQ.neg RatQ.one)) (RatQ.add RatQ.one delta) := by
        have hpos : RatQ.lt RatQ.zero (RatQ.sub delta (RatQ.neg RatQ.one)) :=
          scSub_pos_of_lt hdelLo
        have hadd := RatQ.lt_add_of_pos_right (RatQ.add RatQ.one (RatQ.neg RatQ.one))
                       (RatQ.sub delta (RatQ.neg RatQ.one)) hpos
        have hr : RatQ.eqv (RatQ.add (RatQ.add RatQ.one (RatQ.neg RatQ.one))
                                     (RatQ.sub delta (RatQ.neg RatQ.one)))
                           (RatQ.add RatQ.one delta) := by
          have s1 := scAdd_assoc RatQ.one (RatQ.neg RatQ.one) (RatQ.sub delta (RatQ.neg RatQ.one))
          have s2 := scEqv_add_congr (RatQ.eqv_refl RatQ.one)
                       (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (scSub_add_cancel delta (RatQ.neg RatQ.one)))
          exact RatQ.eqv_trans s1 s2
        exact scLt_of_eqv_right hadd hr
      exact scLt_of_eqv_left (RatQ.eqv_symm (scAdd_neg_self RatQ.one)) hsub
    have hzero : RatQ.eqv RatQ.zero (RatQ.half RatQ.zero) := by decide
    exact scLt_of_eqv_left hzero (half_lt_half h0)
  · have h2 : RatQ.lt (RatQ.add RatQ.one delta) (RatQ.add RatQ.one RatQ.one) := by
      have hpos : RatQ.lt RatQ.zero (RatQ.sub RatQ.one delta) :=
        scSub_pos_of_lt hdelHi
      have hadd := RatQ.lt_add_of_pos_right (RatQ.add RatQ.one delta) (RatQ.sub RatQ.one delta) hpos
      have hr : RatQ.eqv (RatQ.add (RatQ.add RatQ.one delta) (RatQ.sub RatQ.one delta))
                         (RatQ.add RatQ.one RatQ.one) := by
        have s1 := scAdd_assoc RatQ.one delta (RatQ.sub RatQ.one delta)
        have s2 := scEqv_add_congr (RatQ.eqv_refl RatQ.one)
                     (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (scSub_add_cancel RatQ.one delta))
        exact RatQ.eqv_trans s1 s2
      exact scLt_of_eqv_right hadd hr
    have hhalf2 : RatQ.eqv (RatQ.half (RatQ.add RatQ.one RatQ.one)) RatQ.one := by decide
    exact scLt_of_eqv_right (half_lt_half h2) hhalf2

theorem checkAdmissibleBet_iff (lam m0 : RatQ) :
    checkAdmissibleBet lam m0 = true ↔ AdmissibleBetSpec lam m0 := by
  constructor
  · intro h
    exact ⟨(RatQ.bleRat_iff RatQ.zero lam).mp (bool_and_left h),
           (RatQ.bleRat_iff (RatQ.mul lam m0) RatQ.one).mp (bool_and_right h)⟩
  · intro h
    show (RatQ.bleRat RatQ.zero lam && RatQ.bleRat (RatQ.mul lam m0) RatQ.one) = true
    rw [(RatQ.bleRat_iff RatQ.zero lam).mpr h.1,
        (RatQ.bleRat_iff (RatQ.mul lam m0) RatQ.one).mpr h.2]
    rfl

theorem betFactor_nonneg {lam x m0 : RatQ}
    (hbet : AdmissibleBetSpec lam m0) (hx : RatQ.le RatQ.zero x) :
    RatQ.le RatQ.zero (betFactor lam x m0) := by
  have h1 : RatQ.le (RatQ.mul lam RatQ.zero) (RatQ.mul lam x) :=
    RatQ.mul_le_mul_of_nonneg_left hx hbet.1
  have h2 : RatQ.le RatQ.zero (RatQ.mul lam x) :=
    scLe_of_eqv_left (RatQ.eqv_symm (scMul_zero lam)) h1
  have h3 : RatQ.le RatQ.zero (RatQ.sub RatQ.one (RatQ.mul lam m0)) :=
    (scSub_nonneg_iff (RatQ.mul lam m0) RatQ.one).mpr hbet.2
  have hsum := RatQ.add_le_add h3 h2
  have h0 : RatQ.eqv (RatQ.add RatQ.zero RatQ.zero) RatQ.zero := scAdd_zero RatQ.zero
  have hr : RatQ.eqv (RatQ.add (RatQ.sub RatQ.one (RatQ.mul lam m0)) (RatQ.mul lam x))
                     (betFactor lam x m0) := by
    have s1 := scAdd_assoc RatQ.one (RatQ.neg (RatQ.mul lam m0)) (RatQ.mul lam x)
    have s2 := scEqv_add_congr (RatQ.eqv_refl RatQ.one)
                 (RatQ.add_comm_eqv (RatQ.neg (RatQ.mul lam m0)) (RatQ.mul lam x))
    have s3 := scEqv_add_congr (RatQ.eqv_refl RatQ.one) (RatQ.eqv_symm (scMul_sub lam x m0))
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 s3)
  exact scLe_of_eqv_right (scLe_of_eqv_left (RatQ.eqv_symm h0) hsum) hr

theorem futilityFactor_nonneg {lamF x mF : RatQ}
    (hlam0 : RatQ.le RatQ.zero lamF)
    (hlamCap : RatQ.le (RatQ.mul lamF (RatQ.sub RatQ.one mF)) RatQ.one)
    (hx1 : RatQ.le x RatQ.one) :
    RatQ.le RatQ.zero (futilityFactor lamF x mF) := by
  have hsub : RatQ.le (RatQ.sub x mF) (RatQ.sub RatQ.one mF) :=
    RatQ.add_le_add hx1 (RatQ.le_refl (RatQ.neg mF))
  have hmul : RatQ.le (RatQ.mul lamF (RatQ.sub x mF)) (RatQ.mul lamF (RatQ.sub RatQ.one mF)) :=
    RatQ.mul_le_mul_of_nonneg_left hsub hlam0
  exact (scSub_nonneg_iff _ RatQ.one).mpr (RatQ.le_trans hmul hlamCap)

theorem wealthPath_nonneg (k0 m0 : RatQ) (steps : List (RatQ × RatQ))
    (hk0 : RatQ.le RatQ.zero k0)
    (hsteps : ∀ st, st ∈ steps → AdmissibleBetSpec st.1 m0 ∧ RatQ.le RatQ.zero st.2) :
    RatQ.le RatQ.zero (wealthPath k0 m0 steps) := by
  induction steps generalizing k0 with
  | nil => exact hk0
  | cons hd tl ih =>
    have hhd := hsteps hd (List.Mem.head tl)
    have hfac := betFactor_nonneg hhd.1 hhd.2
    exact ih (RatQ.mul k0 (betFactor hd.1 hd.2 m0))
      (RatQ.mul_nonneg hk0 hfac)
      (fun st hst => hsteps st (List.Mem.tail hd hst))

/-! ### Exact Discrete One-Step Supermartingale & Finite-Horizon Ville's Inequality (Prop. 1) -/

theorem branchNextExpWealth_expand (w lam m0 : RatQ) (bs : List (RatQ × RatQ × BettingTree)) :
    RatQ.eqv (branchNextExpWealth w lam m0 bs)
             (RatQ.mul w (RatQ.add (branchProbSum bs)
               (RatQ.mul lam (RatQ.sub (branchMeanX bs) (RatQ.mul (branchProbSum bs) m0))))) := by
  induction bs with
  | nil =>
    have h1 : RatQ.eqv (RatQ.mul RatQ.zero m0) RatQ.zero := scZero_mul m0
    have h2 : RatQ.eqv (RatQ.sub RatQ.zero (RatQ.mul RatQ.zero m0)) RatQ.zero :=
      RatQ.eqv_trans (scEqv_sub_congr (RatQ.eqv_refl RatQ.zero) h1) (scSub_self RatQ.zero)
    have h3 : RatQ.eqv (RatQ.mul lam (RatQ.sub RatQ.zero (RatQ.mul RatQ.zero m0))) RatQ.zero :=
      RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl lam) h2) (scMul_zero lam)
    have h4 : RatQ.eqv (RatQ.add RatQ.zero (RatQ.mul lam (RatQ.sub RatQ.zero (RatQ.mul RatQ.zero m0)))) RatQ.zero :=
      RatQ.eqv_trans (scEqv_add_congr (RatQ.eqv_refl RatQ.zero) h3) (scAdd_zero RatQ.zero)
    exact RatQ.eqv_symm (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl w) h4) (scMul_zero w))
  | cons hd tl ih =>
    rcases hd with ⟨p, x, c⟩
    show RatQ.eqv
      (RatQ.add (RatQ.mul p (RatQ.mul w (betFactor lam x m0))) (branchNextExpWealth w lam m0 tl))
      (RatQ.mul w (RatQ.add (RatQ.add p (branchProbSum tl))
        (RatQ.mul lam (RatQ.sub (RatQ.add (RatQ.mul p x) (branchMeanX tl))
                                (RatQ.mul (RatQ.add p (branchProbSum tl)) m0)))))
    have hhd : RatQ.eqv (RatQ.mul p (RatQ.mul w (betFactor lam x m0)))
                        (RatQ.mul w (RatQ.add p (RatQ.mul lam (RatQ.sub (RatQ.mul p x) (RatQ.mul p m0))))) := by
      have s1 : RatQ.eqv (RatQ.mul p (RatQ.mul w (betFactor lam x m0)))
                         (RatQ.mul w (RatQ.mul p (betFactor lam x m0))) :=
        RatQ.eqv_trans (RatQ.eqv_symm (scMul_assoc p w _))
          (RatQ.eqv_trans (scEqv_mul_congr (RatQ.mul_comm_eqv p w) (RatQ.eqv_refl _))
            (scMul_assoc w p _))
      have s2 : RatQ.eqv (RatQ.mul p (betFactor lam x m0))
                         (RatQ.add p (RatQ.mul p (RatQ.mul lam (RatQ.sub x m0)))) :=
        RatQ.eqv_trans (scMul_add p RatQ.one _)
          (scEqv_add_congr (scMul_one p) (RatQ.eqv_refl _))
      have s3 : RatQ.eqv (RatQ.mul p (RatQ.mul lam (RatQ.sub x m0)))
                         (RatQ.mul lam (RatQ.sub (RatQ.mul p x) (RatQ.mul p m0))) :=
        RatQ.eqv_trans (RatQ.eqv_symm (scMul_assoc p lam _))
          (RatQ.eqv_trans (scEqv_mul_congr (RatQ.mul_comm_eqv p lam) (RatQ.eqv_refl _))
            (RatQ.eqv_trans (scMul_assoc lam p _)
              (scEqv_mul_congr (RatQ.eqv_refl lam) (scMul_sub p x m0))))
      exact RatQ.eqv_trans s1 (scEqv_mul_congr (RatQ.eqv_refl w)
        (RatQ.eqv_trans s2 (scEqv_add_congr (RatQ.eqv_refl p) s3)))
    have hcomb := RatQ.eqv_trans (scEqv_add_congr hhd ih) (RatQ.eqv_symm (scMul_add w _ _))
    -- Rearrange inside `w * (...)`
    have hrearrAdd : ∀ a b c d : RatQ,
        RatQ.eqv (RatQ.add (RatQ.add a b) (RatQ.add c d))
                 (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
      intro a b c d
      exact RatQ.eqv_trans (scAdd_assoc a b (RatQ.add c d))
        (RatQ.eqv_trans (scEqv_add_congr (RatQ.eqv_refl a) (RatQ.eqv_symm (scAdd_assoc b c d)))
          (RatQ.eqv_trans (scEqv_add_congr (RatQ.eqv_refl a)
            (scEqv_add_congr (RatQ.add_comm_eqv b c) (RatQ.eqv_refl d)))
            (RatQ.eqv_trans (scEqv_add_congr (RatQ.eqv_refl a) (scAdd_assoc c b d))
              (RatQ.eqv_symm (scAdd_assoc a c (RatQ.add b d))))))
    have hsubRearr : ∀ a b c d : RatQ,
        RatQ.eqv (RatQ.add (RatQ.sub a b) (RatQ.sub c d))
                 (RatQ.sub (RatQ.add a c) (RatQ.add b d)) := by
      intro a b c d
      exact RatQ.eqv_trans (hrearrAdd a (RatQ.neg b) c (RatQ.neg d))
        (scEqv_add_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (scNeg_add b d)))
    have hlamPart :
        RatQ.eqv (RatQ.add (RatQ.mul lam (RatQ.sub (RatQ.mul p x) (RatQ.mul p m0)))
                           (RatQ.mul lam (RatQ.sub (branchMeanX tl) (RatQ.mul (branchProbSum tl) m0))))
                 (RatQ.mul lam (RatQ.sub (RatQ.add (RatQ.mul p x) (branchMeanX tl))
                                         (RatQ.mul (RatQ.add p (branchProbSum tl)) m0))) :=
      RatQ.eqv_trans (RatQ.eqv_symm (scMul_add lam _ _))
        (scEqv_mul_congr (RatQ.eqv_refl lam)
          (RatQ.eqv_trans (hsubRearr _ _ _ _)
            (scEqv_sub_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (scAdd_mul p (branchProbSum tl) m0)))))
    exact RatQ.eqv_trans hcomb
      (scEqv_mul_congr (RatQ.eqv_refl w)
        (RatQ.eqv_trans (hrearrAdd _ _ _ _)
          (scEqv_add_congr (RatQ.eqv_refl _) hlamPart)))

theorem one_step_supermartingale_sound {w lam m0 : RatQ} {bs : List (RatQ × RatQ × BettingTree)}
    (hw : RatQ.le RatQ.zero w)
    (hlam : RatQ.le RatQ.zero lam)
    (hsum1 : RatQ.eqv (branchProbSum bs) RatQ.one)
    (hnull : RatQ.le (branchMeanX bs) m0) :
    SupermartingaleStepSpec w (branchNextExpWealth w lam m0 bs) := by
  refine ⟨hw, ?_⟩
  have hpm : RatQ.eqv (RatQ.mul (branchProbSum bs) m0) m0 :=
    RatQ.eqv_trans (scEqv_mul_congr hsum1 (RatQ.eqv_refl m0)) (scOne_mul m0)
  have hdiff : RatQ.le (RatQ.sub (branchMeanX bs) (RatQ.mul (branchProbSum bs) m0)) RatQ.zero := by
    have h1 : RatQ.le (RatQ.sub (branchMeanX bs) m0) RatQ.zero := by
      have hs := RatQ.add_le_add hnull (RatQ.le_refl (RatQ.neg m0))
      exact scLe_of_eqv_right hs (scAdd_neg_self m0)
    exact scLe_of_eqv_left (scEqv_sub_congr (RatQ.eqv_refl _) hpm) h1
  have hlamDiff : RatQ.le (RatQ.mul lam (RatQ.sub (branchMeanX bs) (RatQ.mul (branchProbSum bs) m0))) RatQ.zero :=
    scLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_left hdiff hlam) (scMul_zero lam)
  have hfac : RatQ.le (RatQ.add (branchProbSum bs)
                        (RatQ.mul lam (RatQ.sub (branchMeanX bs) (RatQ.mul (branchProbSum bs) m0))))
                      RatQ.one := by
    have h := RatQ.add_le_add (RatQ.le_of_eqv hsum1) hlamDiff
    exact scLe_of_eqv_right h (scAdd_zero RatQ.one)
  have hmul := scLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_left hfac hw) (scMul_one w)
  exact scLe_of_eqv_left (branchNextExpWealth_expand w lam m0 bs) hmul

private theorem branches_exp_le_next
    {w lam m0 : RatQ} {bs : List (RatQ × RatQ × BettingTree)}
    (hp : ∀ br, br ∈ bs → RatQ.le RatQ.zero br.1)
    (hchild : ∀ br, br ∈ bs →
      RatQ.le RatQ.zero (treeExpWealth br.2.2) ∧
      RatQ.le (treeExpWealth br.2.2) (RatQ.mul w (betFactor lam br.2.1 m0))) :
    RatQ.le RatQ.zero (treeBranchesExpWealth bs) ∧
    RatQ.le (treeBranchesExpWealth bs) (branchNextExpWealth w lam m0 bs) := by
  induction bs with
  | nil => exact ⟨RatQ.le_refl RatQ.zero, RatQ.le_refl RatQ.zero⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, x, child⟩
    have hp0 := hp (p, x, child) (List.Mem.head tl)
    have hc := hchild (p, x, child) (List.Mem.head tl)
    have htl := ih (fun br h => hp br (List.Mem.tail _ h))
                   (fun br h => hchild br (List.Mem.tail _ h))
    refine ⟨?_, ?_⟩
    · exact scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero RatQ.zero))
        (RatQ.add_le_add (RatQ.mul_nonneg hp0 hc.1) htl.1)
    · exact RatQ.add_le_add (RatQ.mul_le_mul_of_nonneg_left hc.2 hp0) htl.2

/-- Proposition 1 (Optional Stopping): For ANY finite-horizon adaptive stopping tree under the
    conditional null, `0 ≤ E[K_τ] ≤ K_0`. -/
theorem prop1_optional_stopping_exp_le_root {alpha : RatQ} {t : BettingTree}
    (hv : ValidNullBettingTree alpha t) :
    RatQ.le RatQ.zero (treeExpWealth t) ∧ RatQ.le (treeExpWealth t) t.rootWealth := by
  induction hv with
  | stop hw _ _ => exact ⟨hw, RatQ.le_refl _⟩
  | step hw _ _ hbet hp _ hsum1 hnull hroot _ ih =>
    have hbr := branches_exp_le_next hp (fun br hmem =>
      let hrec := ih br hmem
      ⟨hrec.1, scLe_of_eqv_right hrec.2 (hroot br hmem)⟩)
    have hsup := one_step_supermartingale_sound hw hbet.1 hsum1 hnull
    exact ⟨hbr.1, RatQ.le_trans hbr.2 hsup.2⟩

/-- Proposition 1 (Stopped Wealth is an e-Value): Starting at `K_0 = 1`, `E[K_τ] ≤ 1`. -/
theorem prop1_optional_stopping_evalue {alpha : RatQ} {t : BettingTree}
    (hv : ValidNullBettingTree alpha t) (hK0 : RatQ.eqv t.rootWealth RatQ.one) :
    RatQ.le (treeExpWealth t) RatQ.one :=
  scLe_of_eqv_right (prop1_optional_stopping_exp_le_root hv).2 hK0

private theorem branches_admit_le_alpha_exp
    {alpha : RatQ} {bs : List (RatQ × RatQ × BettingTree)}
    (hp : ∀ br, br ∈ bs → RatQ.le RatQ.zero br.1)
    (hchild : ∀ br, br ∈ bs → RatQ.le (treeAdmitProb br.2.2) (RatQ.mul alpha (treeExpWealth br.2.2))) :
    RatQ.le (treeBranchesAdmitProb bs) (RatQ.mul alpha (treeBranchesExpWealth bs)) := by
  induction bs with
  | nil => exact RatQ.le_of_eqv (RatQ.eqv_symm (scMul_zero alpha))
  | cons hd tl ih =>
    rcases hd with ⟨p, x, child⟩
    have hp0 := hp (p, x, child) (List.Mem.head tl)
    have hc := hchild (p, x, child) (List.Mem.head tl)
    have htl := ih (fun br h => hp br (List.Mem.tail _ h))
                   (fun br h => hchild br (List.Mem.tail _ h))
    have h1 := RatQ.mul_le_mul_of_nonneg_left hc hp0
    have h1' : RatQ.le (RatQ.mul p (treeAdmitProb child))
                       (RatQ.mul alpha (RatQ.mul p (treeExpWealth child))) := by
      have hcomm : RatQ.eqv (RatQ.mul p (RatQ.mul alpha (treeExpWealth child)))
                            (RatQ.mul alpha (RatQ.mul p (treeExpWealth child))) :=
        RatQ.eqv_trans (RatQ.eqv_symm (scMul_assoc p alpha _))
          (RatQ.eqv_trans (scEqv_mul_congr (RatQ.mul_comm_eqv p alpha) (RatQ.eqv_refl _))
            (scMul_assoc alpha p _))
      exact scLe_of_eqv_right h1 hcomm
    have hsum := RatQ.add_le_add h1' htl
    exact scLe_of_eqv_right hsum (RatQ.eqv_symm (scMul_add alpha _ _))

/-- Proposition 1 (Markov-Ville Bridge): `P(admit) ≤ α · E[K_τ] ≤ α · K_0`. -/
theorem prop1_discrete_ville_inequality {alpha : RatQ} {t : BettingTree}
    (halpha : RatQ.le RatQ.zero alpha)
    (hv : ValidNullBettingTree alpha t) :
    RatQ.le (treeAdmitProb t) (RatQ.mul alpha (treeExpWealth t)) ∧
    RatQ.le (treeAdmitProb t) (RatQ.mul alpha t.rootWealth) := by
  have hmarkov : RatQ.le (treeAdmitProb t) (RatQ.mul alpha (treeExpWealth t)) := by
    induction hv with
    | stop hw hadmit hfut =>
      rename_i w admitted fut
      cases admitted with
      | false =>
        show RatQ.le RatQ.zero (RatQ.mul alpha w)
        exact RatQ.mul_nonneg halpha hw
      | true =>
        show RatQ.le RatQ.one (RatQ.mul alpha w)
        exact hadmit rfl
    | step _ _ _ _ hp _ _ _ _ _ ih =>
      exact branches_admit_le_alpha_exp hp (fun br hmem => ih br hmem)
  have hexp := (prop1_optional_stopping_exp_le_root hv).2
  exact ⟨hmarkov, RatQ.le_trans hmarkov (RatQ.mul_le_mul_of_nonneg_left hexp halpha)⟩

/-- Proposition 1 (Tier-1 Spec Bridge): Starting at `K_0 = 1`, `P(admit) ≤ α`. -/
theorem prop1_ville_unit_wealth {alpha : RatQ} {t : BettingTree}
    (halpha : RatQ.le RatQ.zero alpha)
    (hv : ValidNullBettingTree alpha t)
    (hK0 : RatQ.eqv t.rootWealth RatQ.one) :
    VilleAdmitBoundSpec alpha (treeAdmitProb t) := by
  have h := (prop1_discrete_ville_inequality halpha hv).2
  exact scLe_of_eqv_right h (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl alpha) hK0) (scMul_one alpha))

/-! ### Futility Stopping Monotonicity -/

/-- Stronger recursive predicate ensuring all branch probabilities in a `BettingTree` are nonnegative. -/
inductive NonnegBranchProbs : BettingTree → Prop where
  | stop (w : RatQ) (admitted fut : Bool) : NonnegBranchProbs (.stop w admitted fut)
  | step {w lam m0 : RatQ} {bs : List (RatQ × RatQ × BettingTree)}
      (hp : ∀ br, br ∈ bs → RatQ.le RatQ.zero br.1)
      (hchild : ∀ br, br ∈ bs → NonnegBranchProbs br.2.2) :
      NonnegBranchProbs (.step w lam m0 bs)

theorem validTree_nonnegProbs {alpha : RatQ} {t : BettingTree}
    (hv : ValidNullBettingTree alpha t) : NonnegBranchProbs t := by
  induction hv with
  | stop _ _ _ => exact NonnegBranchProbs.stop _ _ _
  | step _ _ _ _ hp _ _ _ _ _ ih => exact NonnegBranchProbs.step hp ih

private theorem branches_futility_le (mask : RatQ → Bool) {bs : List (RatQ × RatQ × BettingTree)}
    (hp : ∀ br, br ∈ bs → RatQ.le RatQ.zero br.1)
    (hchild : ∀ br, br ∈ bs → RatQ.le (treeAdmitProb (applyFutilityMask mask br.2.2)) (treeAdmitProb br.2.2)) :
    RatQ.le (treeBranchesAdmitProb (applyFutilityMaskBranches mask bs)) (treeBranchesAdmitProb bs) := by
  induction bs with
  | nil => exact RatQ.le_refl RatQ.zero
  | cons hd tl ih =>
    rcases hd with ⟨p, x, child⟩
    have hp0 := hp (p, x, child) (List.Mem.head tl)
    have hc := hchild (p, x, child) (List.Mem.head tl)
    have htl := ih (fun br h => hp br (List.Mem.tail _ h))
                   (fun br h => hchild br (List.Mem.tail _ h))
    exact RatQ.add_le_add (RatQ.mul_le_mul_of_nonneg_left hc hp0) htl

/-- Futility stopping strictly preserves or lowers admission probability:
    `P(admit_with_futility) ≤ P(admit)`. -/
theorem prop1_futility_monotonicity (mask : RatQ → Bool) {t : BettingTree}
    (hnn : NonnegBranchProbs t) :
    RatQ.le (treeAdmitProb (applyFutilityMask mask t)) (treeAdmitProb t) := by
  induction hnn with
  | stop w admitted fut =>
    show RatQ.le (treeAdmitProb (if mask w then .stop w false true else .stop w admitted fut))
                 (treeAdmitProb (.stop w admitted fut))
    cases mask w with
    | false => exact RatQ.le_refl _
    | true =>
      cases admitted with
      | false => exact RatQ.le_refl RatQ.zero
      | true => show RatQ.le RatQ.zero RatQ.one; decide
  | step hp _ ih =>
    exact branches_futility_le mask hp ih

/-- Proposition 1 (Futility + Ville Combined): `P(admit_with_futility) ≤ P(admit) ≤ α`. -/
theorem prop1_futility_preserves_ville {alpha : RatQ} {t : BettingTree} (mask : RatQ → Bool)
    (halpha : RatQ.le RatQ.zero alpha)
    (hv : ValidNullBettingTree alpha t)
    (hK0 : RatQ.eqv t.rootWealth RatQ.one) :
    VilleAdmitBoundSpec alpha (treeAdmitProb (applyFutilityMask mask t)) :=
  RatQ.le_trans
    (prop1_futility_monotonicity mask (validTree_nonnegProbs hv))
    (prop1_ville_unit_wealth halpha hv hK0)

/-! ### Constructive Stale-Baseline Failure Counterexample (Sec. 4.2, Sec. 7.2) -/

/-- Any positive comparator drift `Δ_stale > 0` (`E[X] = m_0 + Δ_stale`) strictly breaks the
    test supermartingale condition: `E[K_{n+1} | F_n] = K_n (1 + λ · Δ_stale) > K_n`. -/
theorem stale_baseline_breaks_supermartingale {k lam drift : RatQ}
    (hk : RatQ.lt RatQ.zero k) (hlam : RatQ.lt RatQ.zero lam) (hdrift : RatQ.lt RatQ.zero drift) :
    RatQ.lt k (RatQ.mul k (RatQ.add RatQ.one (RatQ.mul lam drift))) := by
  have hpos : RatQ.lt RatQ.zero (RatQ.mul lam drift) := scMul_pos hlam hdrift
  have h1 : RatQ.lt RatQ.one (RatQ.add RatQ.one (RatQ.mul lam drift)) :=
    RatQ.lt_add_of_pos_right RatQ.one (RatQ.mul lam drift) hpos
  exact scLt_of_eqv_left (RatQ.eqv_symm (scMul_one k)) (scMul_lt_mul_of_pos_left h1 hk)

/-- Concrete stale-baseline witness: a useless skill (`Δ_true = 0`) compared against a stale
    baseline that trails by `+1/2` (`X_i = 1`, `m_0 = 1/2`, `λ = 2`) reaches wealth `2^5 = 32 ≥ 20`
    in 5 steps with probability `1 > α = 1/20`. -/
def staleBaselineWitnessPath : List (RatQ × RatQ) :=
  List.replicate 5 (RatQ.ofInt 2, RatQ.one)

theorem stale_baseline_witness_exceeds_threshold :
    RatQ.le (RatQ.ofInt 20) (wealthPath RatQ.one (scMkQ 1 2) staleBaselineWitnessPath) ∧
    RatQ.eqv (wealthPath RatQ.one (scMkQ 1 2) staleBaselineWitnessPath) (RatQ.ofInt 32) := by
  constructor <;> decide

end SkillCert.Proofs.BettingMartingale
