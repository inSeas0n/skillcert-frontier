/-
  SkillCert.Proofs.ResubmissionPrice — Pillar 4 Proofs: Constructive Rational Log/KL/Entropy
  Intervals (`ConstellationCore.RatInterval` + `Protocol`), Gibbs' Inequality, Theorem 7 Price of
  Resubmission-Proofness, Corollary 8 Divergence/Tail Impossibility, Proposition 9 Minimax Uniform
  & Harmonic Schedules + Redundancy-Capacity, Theorem 10 Learned Laplace-Smoothed Schedule, and
  Theorem 11 Level-Tuned Geometric Grid & Mixture Supermartingale Preservation.
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Spec.BettingMartingale
import SkillCert.Spec.LineageELond
import SkillCert.Spec.ResubmissionPrice
import SkillCert.Core
import SkillCert.Proofs.BettingMartingale
import SkillCert.Proofs.LineageELond

namespace SkillCert.Proofs.ResubmissionPrice

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open ConstellationCore.RatInterval
open SkillCert.Core
open SkillCert.Spec
open SkillCert.Proofs.BettingMartingale

/-! ### Constructive Rational Log Bracket & Gibbs' Inequality -/

/-- Every tangent-sound `LogLaw` lies inside `ratLogQInterval u hu` (`[1 - 1/u, u - 1]`). -/
theorem logLaw_in_ratLogQInterval (L : LogLaw) (u : RatQ) (hu : RatQ.lt RatQ.zero u) :
    RatInterval.contains (ratLogQInterval u hu) (L.fn u hu) :=
  ⟨L.tangent_lo u hu, L.tangent_hi u hu⟩

/-- Every tangent-sound `LogLaw` satisfies `log(1) ≈ 0`. -/
theorem logLaw_one_eqv_zero (L : LogLaw) :
    RatQ.eqv (L.fn RatQ.one (by decide)) RatQ.zero := by
  have hlo := L.tangent_lo RatQ.one (by decide)
  have hhi := L.tangent_hi RatQ.one (by decide)
  have hzLo : RatQ.eqv (ratLogLo RatQ.one (by decide)) RatQ.zero := by decide
  have hzHi : RatQ.eqv (ratLogHi RatQ.one) RatQ.zero := by decide
  exact RatQ.le_antisymm_eqv
    (scLe_of_eqv_right hhi hzHi)
    (scLe_of_eqv_left (RatQ.eqv_symm hzLo) hlo)

/-- Connection to `ConstellationCore.Protocol.logLowerNonneg`: for `u ≥ 1`, `ratLogLo u` matches `x / (1 + x)`. -/
theorem ratLogLo_eqv_protocol_logLower {u : RatQ} (hu1 : RatQ.le RatQ.one u) (hu : RatQ.lt RatQ.zero u) :
    RatQ.eqv (ratLogLo u hu) (logLowerNonneg (RatQ.sub u RatQ.one)) := by
  have hx0 : RatQ.le RatQ.zero (RatQ.sub u RatQ.one) := (scSub_nonneg_iff RatQ.one u).mpr hu1
  have hxnum : (0 : Int) ≤ (RatQ.sub u RatQ.one).num := (RatQ.zero_le_iff _).mp hx0
  have htoNat : ((RatQ.sub u RatQ.one).num.toNat : Int) = (RatQ.sub u RatQ.one).num :=
    Int.toNat_of_nonneg hxnum
  have hsub1 : RatQ.eqv (RatQ.mul (ratLogLo u hu) u) (RatQ.sub u RatQ.one) :=
    RatQ.eqv_trans (scSub_mul RatQ.one (RatQ.divPos RatQ.one u hu) u)
      (scEqv_sub_congr (scOne_mul u) (scDivPos_mul_cancel RatQ.one u hu))
  have hsub2 : RatQ.eqv (RatQ.mul (logLowerNonneg (RatQ.sub u RatQ.one)) u) (RatQ.sub u RatQ.one) := by
    let x := RatQ.sub u RatQ.one
    have hdenEq : ((x.num.toNat + x.den : Nat) : Int) = u.num * ((1 : Nat) : Int) := by
      rw [Int.natCast_add, htoNat]
      show (u.num * ((1 : Nat) : Int) + (-1) * (u.den : Int)) + ((u.den * 1 : Nat) : Int) = u.num * ((1 : Nat) : Int)
      rw [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.mul_one, Int.neg_mul, Int.one_mul, Int.add_assoc]
      have hz : -(u.den : Int) + (u.den : Int) = 0 := by
        rw [Int.add_comm, Int.add_right_neg]
      rw [hz, Int.add_zero]
    show (x.num * u.num) * (x.den : Int) = x.num * (((x.num.toNat + x.den) * u.den : Nat) : Int)
    rw [Int.natCast_mul, hdenEq, Int.natCast_one, Int.mul_one]
    have hxden : (x.den : Int) = (u.den : Int) := by
      show ((u.den * 1 : Nat) : Int) = (u.den : Int)
      rw [Nat.mul_one]
    rw [hxden, Int.mul_assoc]
  have heqMul := RatQ.eqv_trans hsub1 (RatQ.eqv_symm hsub2)
  have hdiv := scDivPos_eqv_congr heqMul (RatQ.eqv_refl u) hu hu
  have hcancelL : RatQ.eqv (RatQ.divPos (RatQ.mul (ratLogLo u hu) u) u hu) (ratLogLo u hu) := by
    apply RatQ.le_antisymm_eqv
    · rw [RatQ.divPos_le_iff _ u _ hu]; exact RatQ.le_refl _
    · rw [RatQ.le_divPos_iff _ u _ hu]; exact RatQ.le_refl _
  have hcancelR : RatQ.eqv (RatQ.divPos (RatQ.mul (logLowerNonneg (RatQ.sub u RatQ.one)) u) u hu)
                           (logLowerNonneg (RatQ.sub u RatQ.one)) := by
    apply RatQ.le_antisymm_eqv
    · rw [RatQ.divPos_le_iff _ u _ hu]; exact RatQ.le_refl _
    · rw [RatQ.le_divPos_iff _ u _ hu]; exact RatQ.le_refl _
  exact RatQ.eqv_trans (RatQ.eqv_symm hcancelL) (RatQ.eqv_trans hdiv hcancelR)

/-- Exact rational identity `klTangentLo π q ≈ ∑ π_k - ∑ q_k`. -/
theorem klTangentLo_eqv_sub {n : Nat} (pi q : Fin n → RatQ) :
    RatQ.eqv (klTangentLo pi q) (RatQ.sub (sumFinRatQ pi) (sumFinRatQ q)) :=
  scSumFinRatQ_sub pi q

/-- Exact rational bridge to `ConstellationCore.Protocol.chiSqFin`:
    for probability distributions `∑ π = ∑ q = 1`, `klTangentHi π q ≈ chiSqFin π q ≥ 0`. -/
theorem klTangentHi_eqv_chiSq {n : Nat} (pi q : Fin n → RatQ)
    (hq : ∀ i, RatQ.lt RatQ.zero (q i))
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one)
    (hqSum : RatQ.eqv (sumFinRatQ q) RatQ.one) :
    RatQ.eqv (klTangentHi pi q hq) (chiSqFin pi q hq) := by
  -- Termwise: (p - q)^2 / q ≈ p * (p/q - 1) + (q - p)
  have hterm : ∀ i : Fin n,
      RatQ.eqv (chiSqTerm (pi i) (q i) (hq i))
               (RatQ.add (RatQ.mul (pi i) (RatQ.sub (RatQ.divPos (pi i) (q i) (hq i)) RatQ.one))
                         (RatQ.sub (q i) (pi i))) := by
    intro i
    let p := pi i
    let qi := q i
    let hqi := hq i
    have hmul : RatQ.eqv (RatQ.mul (RatQ.add (RatQ.mul p (RatQ.sub (RatQ.divPos p qi hqi) RatQ.one))
                                             (RatQ.sub qi p)) qi)
                         (RatQ.sq (RatQ.sub p qi)) := by
      have hA : RatQ.eqv (RatQ.mul (RatQ.mul p (RatQ.sub (RatQ.divPos p qi hqi) RatQ.one)) qi)
                         (RatQ.sub (RatQ.mul p p) (RatQ.mul p qi)) :=
        RatQ.eqv_trans (scMul_assoc p _ qi)
          (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl p)
            (RatQ.eqv_trans (scSub_mul (RatQ.divPos p qi hqi) RatQ.one qi)
              (scEqv_sub_congr (scDivPos_mul_cancel p qi hqi) (scOne_mul qi))))
            (scMul_sub p p qi))
      have hB : RatQ.eqv (RatQ.mul (RatQ.sub qi p) qi)
                         (RatQ.sub (RatQ.mul qi qi) (RatQ.mul p qi)) :=
        scSub_mul qi p qi
      have hS : RatQ.eqv (RatQ.add (RatQ.sub (RatQ.mul p p) (RatQ.mul p qi))
                                   (RatQ.sub (RatQ.mul qi qi) (RatQ.mul p qi)))
                         (RatQ.sq (RatQ.sub p qi)) := by
        -- (p - q)(p - q) ≈ p*p - p*q - (q*p - q*q) ≈ (p*p - p*q) + (q*q - p*q)
        have h1 : RatQ.eqv (RatQ.sq (RatQ.sub p qi))
                           (RatQ.sub (RatQ.mul p (RatQ.sub p qi)) (RatQ.mul qi (RatQ.sub p qi))) :=
          scSub_mul p qi (RatQ.sub p qi)
        have h2 : RatQ.eqv (RatQ.mul p (RatQ.sub p qi)) (RatQ.sub (RatQ.mul p p) (RatQ.mul p qi)) :=
          scMul_sub p p qi
        have h3 : RatQ.eqv (RatQ.neg (RatQ.mul qi (RatQ.sub p qi)))
                           (RatQ.sub (RatQ.mul qi qi) (RatQ.mul p qi)) := by
          have s1 := scMul_sub qi p qi
          have s2 := scEqv_neg_congr s1
          have s3 := scNeg_add (RatQ.mul qi p) (RatQ.neg (RatQ.mul qi qi))
          rw [scNeg_neg] at s3
          exact RatQ.eqv_trans s2
            (RatQ.eqv_trans s3
              (RatQ.eqv_trans (RatQ.add_comm_eqv _ _)
                (scEqv_add_congr (RatQ.eqv_refl _) (scEqv_neg_congr (RatQ.mul_comm_eqv qi p)))))
        exact RatQ.eqv_symm (RatQ.eqv_trans h1 (scEqv_add_congr h2 h3))
      exact RatQ.eqv_trans (scAdd_mul _ _ qi) (RatQ.eqv_trans (scEqv_add_congr hA hB) hS)
    apply RatQ.le_antisymm_eqv
    · unfold chiSqTerm
      rw [RatQ.divPos_le_iff _ qi _ hqi]
      exact RatQ.le_of_eqv (RatQ.eqv_symm hmul)
    · unfold chiSqTerm
      rw [RatQ.le_divPos_iff _ qi _ hqi]
      exact RatQ.le_of_eqv hmul
  have hsumChi : RatQ.eqv (chiSqFin pi q hq)
                          (RatQ.add (klTangentHi pi q hq) (sumFinRatQ (fun i => RatQ.sub (q i) (pi i)))) :=
    RatQ.eqv_trans (scSumFinRatQ_congr hterm) (scSumFinRatQ_add _ _)
  have hzero : RatQ.eqv (sumFinRatQ (fun i => RatQ.sub (q i) (pi i))) RatQ.zero :=
    RatQ.eqv_trans (scSumFinRatQ_sub q pi)
      (RatQ.eqv_trans (scEqv_sub_congr hqSum hpiSum) (scSub_self RatQ.one))
  exact RatQ.eqv_symm (RatQ.eqv_trans hsumChi
    (RatQ.eqv_trans (scEqv_add_congr (RatQ.eqv_refl _) hzero) (scAdd_zero _)))

/-- Constructive `RatInterval` sandwich for `KL(π || q)`:
    `klTangentLo π q ≤ klLog L π q ≤ klTangentHi π q` for EVERY tangent-sound `LogLaw L`! -/
theorem klLog_in_tangent_bracket {n : Nat} (L : LogLaw) (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    RatQ.le (klTangentLo pi q) (klLog L pi q hpi hq) ∧
    RatQ.le (klLog L pi q hpi hq) (klTangentHi pi q hq) := by
  refine ⟨?_, ?_⟩
  · apply scSumFinRatQ_le_sum
    intro i
    have hlo := L.tangent_lo (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i))
    have hmul := RatQ.mul_le_mul_of_nonneg_left hlo (RatQ.le_of_lt (hpi i))
    -- Show pi_i * (1 - 1/(pi_i/q_i)) ≈ pi_i - q_i
    have hinv : RatQ.eqv (RatQ.divPos RatQ.one (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i)))
                         (RatQ.divPos (q i) (pi i) (hpi i)) := by
      have hprod : RatQ.eqv (RatQ.mul (RatQ.divPos (q i) (pi i) (hpi i)) (RatQ.divPos (pi i) (q i) (hq i))) RatQ.one :=
        RatQ.eqv_trans (scDivPos_mul_divPos (hpi i) (hq i))
          (by
            have hden := scMul_pos (hpi i) (hq i)
            apply RatQ.le_antisymm_eqv
            · rw [RatQ.divPos_le_iff _ _ RatQ.one hden]
              exact RatQ.le_of_eqv (RatQ.eqv_trans (RatQ.mul_comm_eqv (q i) (pi i)) (RatQ.eqv_symm (scOne_mul _)))
            · rw [RatQ.le_divPos_iff _ _ RatQ.one hden]
              exact RatQ.le_of_eqv (RatQ.eqv_trans (scOne_mul _) (RatQ.mul_comm_eqv (pi i) (q i))))
      apply RatQ.le_antisymm_eqv
      · rw [RatQ.divPos_le_iff RatQ.one _ _ (scDivPos_pos (hpi i) (hq i))]
        exact RatQ.le_of_eqv (RatQ.eqv_symm hprod)
      · rw [RatQ.le_divPos_iff RatQ.one _ _ (scDivPos_pos (hpi i) (hq i))]
        exact RatQ.le_of_eqv hprod
    have hEq : RatQ.eqv (RatQ.mul (pi i) (ratLogLo (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i))))
                        (RatQ.sub (pi i) (q i)) :=
      RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl (pi i)) (scEqv_sub_congr (RatQ.eqv_refl RatQ.one) hinv))
        (RatQ.eqv_trans (scMul_sub (pi i) RatQ.one (RatQ.divPos (q i) (pi i) (hpi i)))
          (scEqv_sub_congr (scMul_one (pi i)) (scMul_divPos_cancel (q i) (pi i) (hpi i))))
    exact scLe_of_eqv_left (RatQ.eqv_symm hEq) hmul
  · apply scSumFinRatQ_le_sum
    intro i
    have hhi := L.tangent_hi (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i))
    exact RatQ.mul_le_mul_of_nonneg_left hhi (RatQ.le_of_lt (hpi i))

/-- Constructive Gibbs' Inequality (`GibbsKLNonnegSpec`, Thm. 7):
    For any probability `π` (`∑ π_k = 1`) and positive sub-probability `q` (`∑ q_k ≤ 1`),
    `KL(π || q) ≥ 1 - ∑ q_k ≥ 0`! -/
theorem gibbs_kl_nonneg {n : Nat} (L : LogLaw) (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    GibbsKLNonnegSpec pi q (klLog L pi q hpi hq) := by
  intro ⟨_, hpiSum, _, hqSum⟩
  have h1 : RatQ.le RatQ.zero (RatQ.sub RatQ.one (sumFinRatQ q)) :=
    (scSub_nonneg_iff (sumFinRatQ q) RatQ.one).mpr hqSum
  have h2 : RatQ.eqv (klTangentLo pi q) (RatQ.sub RatQ.one (sumFinRatQ q)) :=
    RatQ.eqv_trans (klTangentLo_eqv_sub pi q) (scEqv_sub_congr hpiSum (RatQ.eqv_refl _))
  exact RatQ.le_trans (scLe_of_eqv_right h1 (RatQ.eqv_symm h2))
    (klLog_in_tangent_bracket L pi q hpi hq).1

/-- Constructive `QInterval` enclosing `KL(π || q)` for any `LogLaw`. -/
def klTangentQInterval {n : Nat} (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) : QInterval :=
  ⟨klTangentLo pi q, klTangentHi pi q hq, by
    apply scSumFinRatQ_le_sum
    intro i
    have hle := ratLogLo_le_ratLogHi (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i))
    have hmul := RatQ.mul_le_mul_of_nonneg_left hle (RatQ.le_of_lt (hpi i))
    have hinv : RatQ.eqv (RatQ.divPos RatQ.one (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i)))
                         (RatQ.divPos (q i) (pi i) (hpi i)) := by
      have hprod : RatQ.eqv (RatQ.mul (RatQ.divPos (q i) (pi i) (hpi i)) (RatQ.divPos (pi i) (q i) (hq i))) RatQ.one :=
        RatQ.eqv_trans (scDivPos_mul_divPos (hpi i) (hq i))
          (by
            have hden := scMul_pos (hpi i) (hq i)
            apply RatQ.le_antisymm_eqv
            · rw [RatQ.divPos_le_iff _ _ RatQ.one hden]
              exact RatQ.le_of_eqv (RatQ.eqv_trans (RatQ.mul_comm_eqv (q i) (pi i)) (RatQ.eqv_symm (scOne_mul _)))
            · rw [RatQ.le_divPos_iff _ _ RatQ.one hden]
              exact RatQ.le_of_eqv (RatQ.eqv_trans (scOne_mul _) (RatQ.mul_comm_eqv (pi i) (q i))))
      apply RatQ.le_antisymm_eqv
      · rw [RatQ.divPos_le_iff RatQ.one _ _ (scDivPos_pos (hpi i) (hq i))]
        exact RatQ.le_of_eqv (RatQ.eqv_symm hprod)
      · rw [RatQ.le_divPos_iff RatQ.one _ _ (scDivPos_pos (hpi i) (hq i))]
        exact RatQ.le_of_eqv hprod
    have hEq : RatQ.eqv (RatQ.mul (pi i) (ratLogLo (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i))))
                        (RatQ.sub (pi i) (q i)) :=
      RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl (pi i)) (scEqv_sub_congr (RatQ.eqv_refl RatQ.one) hinv))
        (RatQ.eqv_trans (scMul_sub (pi i) RatQ.one (RatQ.divPos (q i) (pi i) (hpi i)))
          (scEqv_sub_congr (scMul_one (pi i)) (scMul_divPos_cancel (q i) (pi i) (hpi i))))
    exact scLe_of_eqv_left (RatQ.eqv_symm hEq) hmul⟩

theorem klLog_mem_klTangentQInterval {n : Nat} (L : LogLaw) (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    RatInterval.contains (klTangentQInterval pi q hpi hq) (klLog L pi q hpi hq) :=
  klLog_in_tangent_bracket L pi q hpi hq

/-! ### Entropy, Cross-Entropy Decomposition & Theorem 7 Price of Resubmission-Proofness -/

/-- Exact decomposition `H(π, q) = H(π) + KL(π || q)` under any `LogLaw`. -/
theorem crossEntropy_eqv_entropy_add_kl {n : Nat} (L : LogLaw) (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    RatQ.eqv (crossEntropyLog L pi q hq)
             (RatQ.add (entropyLog L pi hpi) (klLog L pi q hpi hq)) := by
  have hterm : ∀ i : Fin n,
      RatQ.eqv
        (RatQ.mul (pi i) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))
        (RatQ.add
          (RatQ.mul (pi i) (L.fn (RatQ.divPos RatQ.one (pi i) (hpi i)) (scDivPos_pos (by decide) (hpi i))))
          (RatQ.mul (pi i) (L.fn (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i))))) := by
    intro i
    have hprod : RatQ.eqv
        (RatQ.mul (RatQ.divPos RatQ.one (pi i) (hpi i)) (RatQ.divPos (pi i) (q i) (hq i)))
        (RatQ.divPos RatQ.one (q i) (hq i)) := by
      have h1 := @scDivPos_mul_divPos RatQ.one (pi i) (pi i) (q i) (hpi i) (hq i)
      have hnum : RatQ.eqv (RatQ.mul RatQ.one (pi i)) (pi i) := scOne_mul (pi i)
      have hmulQ : RatQ.eqv (RatQ.mul (RatQ.divPos (RatQ.mul RatQ.one (pi i)) (RatQ.mul (pi i) (q i)) (scMul_pos (hpi i) (hq i))) (q i)) RatQ.one := by
        have h3 : RatQ.eqv (RatQ.mul (RatQ.divPos RatQ.one (q i) (hq i)) (RatQ.mul (pi i) (q i))) (pi i) :=
          RatQ.eqv_trans (RatQ.eqv_symm (scMul_assoc _ (pi i) (q i)))
            (RatQ.eqv_trans (scEqv_mul_congr (RatQ.mul_comm_eqv _ (pi i)) (RatQ.eqv_refl (q i)))
              (RatQ.eqv_trans (scMul_assoc (pi i) _ (q i))
                (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl (pi i)) (scDivPos_mul_cancel RatQ.one (q i) (hq i)))
                  (scMul_one (pi i)))))
        have h4 : RatQ.eqv (RatQ.divPos (RatQ.mul RatQ.one (pi i)) (RatQ.mul (pi i) (q i)) (scMul_pos (hpi i) (hq i)))
                           (RatQ.divPos RatQ.one (q i) (hq i)) := by
          have hd := scMul_pos (hpi i) (hq i)
          apply RatQ.le_antisymm_eqv
          · rw [RatQ.divPos_le_iff _ _ _ hd]
            exact RatQ.le_of_eqv (RatQ.eqv_trans hnum (RatQ.eqv_symm h3))
          · rw [RatQ.le_divPos_iff _ _ _ hd]
            exact RatQ.le_of_eqv (RatQ.eqv_trans h3 (RatQ.eqv_symm hnum))
        exact RatQ.eqv_trans (scEqv_mul_congr h4 (RatQ.eqv_refl (q i))) (scDivPos_mul_cancel RatQ.one (q i) (hq i))
      have h4 : RatQ.eqv (RatQ.divPos (RatQ.mul RatQ.one (pi i)) (RatQ.mul (pi i) (q i)) (scMul_pos (hpi i) (hq i)))
                         (RatQ.divPos RatQ.one (q i) (hq i)) := by
        apply RatQ.le_antisymm_eqv
        · rw [RatQ.le_divPos_iff RatQ.one (q i) _ (hq i)]; exact RatQ.le_of_eqv hmulQ
        · rw [RatQ.divPos_le_iff RatQ.one (q i) _ (hq i)]; exact RatQ.le_of_eqv (RatQ.eqv_symm hmulQ)
      exact RatQ.eqv_trans h1 h4
    have h1Pos : RatQ.lt RatQ.zero RatQ.one := by decide
    have hinvQ := scDivPos_pos h1Pos (hq i)
    have hinvPi := scDivPos_pos h1Pos (hpi i)
    have hdivPQ := scDivPos_pos (hpi i) (hq i)
    have hlog := RatQ.eqv_trans
      (L.congr hinvQ (scMul_pos hinvPi hdivPQ) (RatQ.eqv_symm hprod))
      (L.mul_add (RatQ.divPos RatQ.one (pi i) (hpi i)) (RatQ.divPos (pi i) (q i) (hq i)) hinvPi hdivPQ)
    exact RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl (pi i)) hlog) (scMul_add (pi i) _ _)
  exact RatQ.eqv_trans (scSumFinRatQ_congr hterm) (scSumFinRatQ_add _ _)

/-- Shannon entropy is nonnegative for any probability distribution (`π_k ≤ 1 → log(1/π_k) ≥ 0`). -/
theorem entropyLog_nonneg {n : Nat} (L : LogLaw) (pi : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i))
    (hpiLe1 : ∀ i, RatQ.le (pi i) RatQ.one) :
    RatQ.le RatQ.zero (entropyLog L pi hpi) := by
  apply sumFinRatQ_nonneg
  intro i
  have h1le : RatQ.le RatQ.one (RatQ.divPos RatQ.one (pi i) (hpi i)) := by
    rw [RatQ.le_divPos_iff RatQ.one (pi i) RatQ.one (hpi i)]
    exact scLe_of_eqv_left (scOne_mul (pi i)) (hpiLe1 i)
  have hlog : RatQ.le RatQ.zero (L.fn (RatQ.divPos RatQ.one (pi i) (hpi i)) (scDivPos_pos (by decide) (hpi i))) :=
    scLe_of_eqv_left (RatQ.eqv_symm (logLaw_one_eqv_zero L)) (L.mono (by decide) _ h1le)
  exact RatQ.mul_nonneg (RatQ.le_of_lt (hpi i)) hlog

/-- Theorem 7(a) Lower Bound (Price of Resubmission-Proofness):
    Averaging per-attempt lower bounds `K_inf · E[τ_k] ≥ (1-β) log(1/(α_bar q_k)) - h(β)`
    over `π` yields `K_inf · C ≥ (1-β)(log(1/α_bar) + H(π) + KL(π || q)) - h(β)`. -/
theorem thm7a_lower_bound {n : Nat} (L : LogLaw) (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i))
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one)
    {alphaBar beta hBeta kInf : RatQ} {tauK : Fin n → RatQ}
    (hAlphaBar : RatQ.lt RatQ.zero alphaBar)
    (hStep : ∀ i, RatQ.le
      (RatQ.sub (RatQ.mul (RatQ.sub RatQ.one beta)
        (RatQ.add (L.fn (RatQ.divPos RatQ.one alphaBar hAlphaBar) (scDivPos_pos (by decide) hAlphaBar))
                  (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))) hBeta)
      (RatQ.mul kInf (tauK i))) :
    let logInvAB := L.fn (RatQ.divPos RatQ.one alphaBar hAlphaBar) (scDivPos_pos (by decide) hAlphaBar)
    let C := sumFinRatQ (fun i => RatQ.mul (pi i) (tauK i))
    RatQ.le
      (RatQ.sub (RatQ.mul (RatQ.sub RatQ.one beta)
        (RatQ.add logInvAB (RatQ.add (entropyLog L pi hpi) (klLog L pi q hpi hq)))) hBeta)
      (RatQ.mul kInf C) := by
  intro logInvAB C
  have hsum := scSumFinRatQ_le_sum (fun i =>
    RatQ.mul_le_mul_of_nonneg_left (hStep i) (RatQ.le_of_lt (hpi i)))
  -- Simplify RHS: ∑ pi_i * (kInf * tauK_i) ≈ kInf * C
  have hR : RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (pi i) (RatQ.mul kInf (tauK i)))) (RatQ.mul kInf C) := by
    have hsw : ∀ i, RatQ.eqv (RatQ.mul (pi i) (RatQ.mul kInf (tauK i))) (RatQ.mul kInf (RatQ.mul (pi i) (tauK i))) := fun i =>
      RatQ.eqv_trans (RatQ.eqv_symm (scMul_assoc (pi i) kInf (tauK i)))
        (RatQ.eqv_trans (scEqv_mul_congr (RatQ.mul_comm_eqv (pi i) kInf) (RatQ.eqv_refl (tauK i)))
          (scMul_assoc kInf (pi i) (tauK i)))
    exact RatQ.eqv_trans (scSumFinRatQ_congr hsw) (scSumFinRatQ_mul_left kInf _)
  -- Simplify LHS: ∑ pi_i * ((1-β)*(logInvAB + log(1/q_i)) - hBeta) ≈ (1-β)*(logInvAB + H(π) + KL(π||q)) - hBeta
  let omb := RatQ.sub RatQ.one beta
  have hL : RatQ.eqv
      (sumFinRatQ (fun i => RatQ.mul (pi i)
        (RatQ.sub (RatQ.mul omb (RatQ.add logInvAB (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))) hBeta)))
      (RatQ.sub (RatQ.mul omb (RatQ.add logInvAB (RatQ.add (entropyLog L pi hpi) (klLog L pi q hpi hq)))) hBeta) := by
    have hsplit : ∀ i,
        RatQ.eqv
          (RatQ.mul (pi i) (RatQ.sub (RatQ.mul omb (RatQ.add logInvAB (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))) hBeta))
          (RatQ.sub (RatQ.mul omb (RatQ.add (RatQ.mul (pi i) logInvAB)
            (RatQ.mul (pi i) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))))
            (RatQ.mul (pi i) hBeta)) := by
      intro i
      have s1 := scMul_sub (pi i) (RatQ.mul omb (RatQ.add logInvAB
        (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))) hBeta
      have s2 : RatQ.eqv
          (RatQ.mul (pi i) (RatQ.mul omb (RatQ.add logInvAB
            (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))))
          (RatQ.mul omb (RatQ.add (RatQ.mul (pi i) logInvAB)
            (RatQ.mul (pi i) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))))) :=
        RatQ.eqv_trans (RatQ.eqv_symm (scMul_assoc (pi i) omb _))
          (RatQ.eqv_trans (scEqv_mul_congr (RatQ.mul_comm_eqv (pi i) omb) (RatQ.eqv_refl _))
            (RatQ.eqv_trans (scMul_assoc omb (pi i) _)
              (scEqv_mul_congr (RatQ.eqv_refl omb) (scMul_add (pi i) logInvAB _))))
      exact RatQ.eqv_trans s1 (scEqv_sub_congr s2 (RatQ.eqv_refl _))
    have hs1 := RatQ.eqv_trans (scSumFinRatQ_congr hsplit) (scSumFinRatQ_sub _ _)
    have hsA : RatQ.eqv
        (sumFinRatQ (fun i => RatQ.mul omb (RatQ.add (RatQ.mul (pi i) logInvAB)
          (RatQ.mul (pi i) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))))))
        (RatQ.mul omb (RatQ.add logInvAB (RatQ.add (entropyLog L pi hpi) (klLog L pi q hpi hq)))) :=
      RatQ.eqv_trans (scSumFinRatQ_mul_left omb _)
        (scEqv_mul_congr (RatQ.eqv_refl omb)
          (RatQ.eqv_trans (scSumFinRatQ_add _ _)
            (scEqv_add_congr
              (RatQ.eqv_trans (scSumFinRatQ_mul_right pi logInvAB)
                (RatQ.eqv_trans (scEqv_mul_congr hpiSum (RatQ.eqv_refl logInvAB)) (scOne_mul logInvAB)))
              (crossEntropy_eqv_entropy_add_kl L pi q hpi hq))))
    have hsB : RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (pi i) hBeta)) hBeta :=
      RatQ.eqv_trans (scSumFinRatQ_mul_right pi hBeta)
        (RatQ.eqv_trans (scEqv_mul_congr hpiSum (RatQ.eqv_refl hBeta)) (scOne_mul hBeta))
    exact RatQ.eqv_trans hs1 (scEqv_sub_congr hsA hsB)
  exact scLe_of_eqv_right (scLe_of_eqv_left (RatQ.eqv_symm hL) hsum) hR

/-- Theorem 7(b) Upper Bound:
    Averaging `g_P · E[τ_k] ≤ log(1/α) + log(1/q_k) + log(1/m_0)` over `π` yields
    `g_P · C ≤ log(1/α) + H(π) + KL(π || q) + log(1/m_0)`. -/
theorem thm7b_upper_bound {n : Nat} (L : LogLaw) (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i))
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one)
    {alpha m0 gP : RatQ} {tauK : Fin n → RatQ}
    (hAlpha : RatQ.lt RatQ.zero alpha) (hM0 : RatQ.lt RatQ.zero m0)
    (hStep : ∀ i, RatQ.le (RatQ.mul gP (tauK i))
      (RatQ.add (RatQ.add (L.fn (RatQ.divPos RatQ.one alpha hAlpha) (scDivPos_pos (by decide) hAlpha))
                          (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))
                (L.fn (RatQ.divPos RatQ.one m0 hM0) (scDivPos_pos (by decide) hM0)))) :
    let logInvA := L.fn (RatQ.divPos RatQ.one alpha hAlpha) (scDivPos_pos (by decide) hAlpha)
    let logInvM0 := L.fn (RatQ.divPos RatQ.one m0 hM0) (scDivPos_pos (by decide) hM0)
    let C := sumFinRatQ (fun i => RatQ.mul (pi i) (tauK i))
    RatQ.le (RatQ.mul gP C)
      (RatQ.add (RatQ.add logInvA (RatQ.add (entropyLog L pi hpi) (klLog L pi q hpi hq))) logInvM0) := by
  intro logInvA logInvM0 C
  have hsum := scSumFinRatQ_le_sum (fun i =>
    RatQ.mul_le_mul_of_nonneg_left (hStep i) (RatQ.le_of_lt (hpi i)))
  have hL : RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (pi i) (RatQ.mul gP (tauK i)))) (RatQ.mul gP C) := by
    have hsw : ∀ i, RatQ.eqv (RatQ.mul (pi i) (RatQ.mul gP (tauK i))) (RatQ.mul gP (RatQ.mul (pi i) (tauK i))) := fun i =>
      RatQ.eqv_trans (RatQ.eqv_symm (scMul_assoc (pi i) gP (tauK i)))
        (RatQ.eqv_trans (scEqv_mul_congr (RatQ.mul_comm_eqv (pi i) gP) (RatQ.eqv_refl (tauK i)))
          (scMul_assoc gP (pi i) (tauK i)))
    exact RatQ.eqv_trans (scSumFinRatQ_congr hsw) (scSumFinRatQ_mul_left gP _)
  have hR : RatQ.eqv
      (sumFinRatQ (fun i => RatQ.mul (pi i) (RatQ.add (RatQ.add logInvA (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))) logInvM0)))
      (RatQ.add (RatQ.add logInvA (RatQ.add (entropyLog L pi hpi) (klLog L pi q hpi hq))) logInvM0) := by
    have hsp : ∀ i,
        RatQ.eqv
          (RatQ.mul (pi i) (RatQ.add (RatQ.add logInvA (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))) logInvM0))
          (RatQ.add (RatQ.add (RatQ.mul (pi i) logInvA)
            (RatQ.mul (pi i) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))))
            (RatQ.mul (pi i) logInvM0)) := fun i =>
      RatQ.eqv_trans (scMul_add (pi i) _ logInvM0)
        (scEqv_add_congr (scMul_add (pi i) logInvA _) (RatQ.eqv_refl _))
    exact RatQ.eqv_trans (scSumFinRatQ_congr hsp)
      (RatQ.eqv_trans (scSumFinRatQ_add _ _)
        (scEqv_add_congr
          (RatQ.eqv_trans (scSumFinRatQ_add _ _)
            (scEqv_add_congr
              (RatQ.eqv_trans (scSumFinRatQ_mul_right pi logInvA)
                (RatQ.eqv_trans (scEqv_mul_congr hpiSum (RatQ.eqv_refl logInvA)) (scOne_mul logInvA)))
              (crossEntropy_eqv_entropy_add_kl L pi q hpi hq)))
          (RatQ.eqv_trans (scSumFinRatQ_mul_right pi logInvM0)
            (RatQ.eqv_trans (scEqv_mul_congr hpiSum (RatQ.eqv_refl logInvM0)) (scOne_mul logInvM0)))))
  exact scLe_of_eqv_right (scLe_of_eqv_left (RatQ.eqv_symm hL) hsum) hR

/-- Theorem 7 Eq. (4) Pillar-13 `QInterval` Sandwich (Power-One Kelly Bet):
    `K_inf · C ∈ [L_bar, L_bar + log(1/m_0)]` with width `log(1/m_0)` independent of `π` and `q`. -/
theorem thm7_eq4_interval_sandwich {n : Nat} (L : LogLaw) (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i))
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one)
    {alpha m0 kInf : RatQ} {tauK : Fin n → RatQ}
    (hAlpha : RatQ.lt RatQ.zero alpha)
    (hM0Pos : RatQ.lt RatQ.zero m0) (hM0Le1 : RatQ.le m0 RatQ.one)
    (hLo : ∀ i, RatQ.le
      (RatQ.add (L.fn (RatQ.divPos RatQ.one alpha hAlpha) (scDivPos_pos (by decide) hAlpha))
                (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))
      (RatQ.mul kInf (tauK i)))
    (hHi : ∀ i, RatQ.le (RatQ.mul kInf (tauK i))
      (RatQ.add (RatQ.add (L.fn (RatQ.divPos RatQ.one alpha hAlpha) (scDivPos_pos (by decide) hAlpha))
                          (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))
                (L.fn (RatQ.divPos RatQ.one m0 hM0Pos) (scDivPos_pos (by decide) hM0Pos)))) :
    let logInvA := L.fn (RatQ.divPos RatQ.one alpha hAlpha) (scDivPos_pos (by decide) hAlpha)
    let logInvM0 := L.fn (RatQ.divPos RatQ.one m0 hM0Pos) (scDivPos_pos (by decide) hM0Pos)
    let lBar := RatQ.add logInvA (RatQ.add (entropyLog L pi hpi) (klLog L pi q hpi hq))
    have hM0Nonneg : RatQ.le RatQ.zero logInvM0 := by
      have h1le : RatQ.le RatQ.one (RatQ.divPos RatQ.one m0 hM0Pos) := by
        rw [RatQ.le_divPos_iff RatQ.one m0 RatQ.one hM0Pos]
        exact scLe_of_eqv_left (scOne_mul m0) hM0Le1
      exact scLe_of_eqv_left (RatQ.eqv_symm (logLaw_one_eqv_zero L)) (L.mono (by decide) _ h1le)
    ResubmissionPriceSpec (RatQ.mul kInf (sumFinRatQ (fun i => RatQ.mul (pi i) (tauK i))))
      (thm7PriceQInterval lBar logInvM0 hM0Nonneg) := by
  intro logInvA logInvM0 lBar hM0Nonneg
  refine ⟨?_, thm7b_upper_bound L pi q hpi hq hpiSum hAlpha hM0Pos hHi⟩
  have hStep0 : ∀ i, RatQ.le
      (RatQ.sub (RatQ.mul (RatQ.sub RatQ.one RatQ.zero)
        (RatQ.add logInvA (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))) RatQ.zero)
      (RatQ.mul kInf (tauK i)) := by
    intro i
    have h10 : RatQ.eqv (RatQ.sub RatQ.one RatQ.zero) RatQ.one := by decide
    have hs : RatQ.eqv
        (RatQ.sub (RatQ.mul (RatQ.sub RatQ.one RatQ.zero)
          (RatQ.add logInvA (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))) RatQ.zero)
        (RatQ.add logInvA (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))) :=
      RatQ.eqv_trans (scAdd_zero _)
        (RatQ.eqv_trans (scEqv_mul_congr h10 (RatQ.eqv_refl _)) (scOne_mul _))
    exact scLe_of_eqv_left hs (hLo i)
  have h7a := thm7a_lower_bound L pi q hpi hq hpiSum hAlpha hStep0
  have h10 : RatQ.eqv (RatQ.sub RatQ.one RatQ.zero) RatQ.one := by decide
  have hlEq : RatQ.eqv lBar (RatQ.sub (RatQ.mul (RatQ.sub RatQ.one RatQ.zero) lBar) RatQ.zero) :=
    RatQ.eqv_symm (RatQ.eqv_trans (scAdd_zero _)
      (RatQ.eqv_trans (scEqv_mul_congr h10 (RatQ.eqv_refl lBar)) (scOne_mul lBar)))
  exact scLe_of_eqv_left hlEq h7a

/-! ### Corollary 8 (No Schedule Is Cheap Everywhere) & Harmonic Divergence -/

/-- Pigeonhole minimum weight: for any sub-probability `q` on `Fin N` (`N > 0`, `∑ q ≤ 1`),
    there exists some attempt `k` with `q_k ≤ 1/N` (costing at least `log N` nats). -/
theorem cor8_exists_weight_le_inv_n {N : Nat} (hN : 0 < N) (q : Fin N → RatQ)
    (hqSum : RatQ.le (sumFinRatQ q) RatQ.one) :
    ∃ k : Fin N, RatQ.le (q k) (RatQ.mkQ 1 N hN) := by
  -- Constructive finite search: if all q_k > 1/N, then ∑ q_k > N * (1/N) = 1, contradiction!
  have hsearch : ∀ (m : Nat) (f : Fin m → RatQ),
      (∃ i : Fin m, RatQ.le (f i) (RatQ.mkQ 1 N hN)) ∨
      (∀ i : Fin m, RatQ.lt (RatQ.mkQ 1 N hN) (f i)) := by
    intro m
    induction m with
    | zero => intro _; exact Or.inr (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
    | succ k ih =>
      intro f
      cases hdec : RatQ.bleRat (f ⟨k, Nat.lt_succ_self k⟩) (RatQ.mkQ 1 N hN) with
      | true => exact Or.inl ⟨⟨k, Nat.lt_succ_self k⟩, (RatQ.bleRat_iff _ _).mp hdec⟩
      | false =>
        have hlt : RatQ.lt (RatQ.mkQ 1 N hN) (f ⟨k, Nat.lt_succ_self k⟩) := by
          have hnot : ¬ RatQ.le (f ⟨k, Nat.lt_succ_self k⟩) (RatQ.mkQ 1 N hN) := fun h =>
            Bool.noConfusion (Eq.trans ((RatQ.bleRat_iff _ _).mpr h).symm hdec)
          exact Int.not_le.mp hnot
        cases ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
        | inl hex =>
          rcases hex with ⟨j, hj⟩
          exact Or.inl ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
        | inr hall =>
          refine Or.inr (fun i => ?_)
          by_cases heq : i.val = k
          · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
            rw [this]; exact hlt
          · have hlti : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) heq
            exact hall ⟨i.val, hlti⟩
  cases hsearch N q with
  | inl hex => exact hex
  | inr hall =>
    -- Sum of strict inequalities over N ≥ 1 terms gives 1 < ∑ q, contradicting ∑ q ≤ 1
    have hgt : ∀ (m : Nat) (hm : 0 < m) (f : Fin m → RatQ),
        (∀ i : Fin m, RatQ.lt (RatQ.mkQ 1 N hN) (f i)) →
        RatQ.lt (RatQ.mul (RatQ.ofNat m) (RatQ.mkQ 1 N hN)) (sumFinRatQ f) := by
      intro m
      induction m with
      | zero => intro hm; exact False.elim (Nat.lt_irrefl 0 hm)
      | succ k ih =>
        intro _ f hf
        cases k with
        | zero =>
          have h1 : RatQ.eqv (RatQ.mul (RatQ.ofNat 1) (RatQ.mkQ 1 N hN)) (RatQ.mkQ 1 N hN) :=
            scOne_mul _
          have h2 : RatQ.eqv (sumFinRatQ f) (f ⟨0, Nat.zero_lt_one⟩) :=
            scZero_add (f ⟨0, Nat.zero_lt_one⟩)
          exact scLt_of_eqv_right (scLt_of_eqv_left h1 (hf ⟨0, Nat.zero_lt_one⟩)) (RatQ.eqv_symm h2)
        | succ r =>
          have hpre := ih (Nat.zero_lt_succ r) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                         (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          have hlast := hf ⟨r + 1, Nat.lt_succ_self (r + 1)⟩
          have hadd : RatQ.lt (RatQ.add (RatQ.mul (RatQ.ofNat (r + 1)) (RatQ.mkQ 1 N hN)) (RatQ.mkQ 1 N hN))
                              (RatQ.add (sumFinRatQ (fun i : Fin (r + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                                        (f ⟨r + 1, Nat.lt_succ_self (r + 1)⟩)) := by
            have hstep1 : RatQ.lt (RatQ.add (RatQ.mul (RatQ.ofNat (r + 1)) (RatQ.mkQ 1 N hN)) (RatQ.mkQ 1 N hN))
                                  (RatQ.add (sumFinRatQ (fun i : Fin (r + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (RatQ.mkQ 1 N hN)) := by
              have hpos : RatQ.lt RatQ.zero (RatQ.sub (sumFinRatQ (fun i : Fin (r + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                                                      (RatQ.mul (RatQ.ofNat (r + 1)) (RatQ.mkQ 1 N hN))) :=
                scSub_pos_of_lt hpre
              let a0 := RatQ.mul (RatQ.ofNat (r + 1)) (RatQ.mkQ 1 N hN)
              let b0 := sumFinRatQ (fun i : Fin (r + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              let c0 := RatQ.mkQ 1 N hN
              have hA := RatQ.lt_add_of_pos_right (RatQ.add a0 c0) (RatQ.sub b0 a0) hpos
              have hEq : RatQ.eqv (RatQ.add (RatQ.add a0 c0) (RatQ.sub b0 a0)) (RatQ.add b0 c0) := by
                have s1 := scAdd_assoc a0 c0 (RatQ.sub b0 a0)
                have s2 := scEqv_add_congr (RatQ.eqv_refl a0) (RatQ.add_comm_eqv c0 (RatQ.sub b0 a0))
                have s3 := RatQ.eqv_symm (scAdd_assoc a0 (RatQ.sub b0 a0) c0)
                have s4 := scEqv_add_congr
                  (RatQ.eqv_trans (RatQ.add_comm_eqv a0 (RatQ.sub b0 a0)) (scSub_add_cancel b0 a0))
                  (RatQ.eqv_refl c0)
                exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4))
              exact scLt_of_eqv_right hA hEq
            have hstep2 := RatQ.add_le_add
              (RatQ.le_refl (sumFinRatQ (fun i : Fin (r + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
              (RatQ.le_of_lt hlast)
            exact RatQ.lt_of_lt_of_le hstep1 hstep2
          have hL : RatQ.eqv (RatQ.mul (RatQ.ofNat (r + 2)) (RatQ.mkQ 1 N hN))
                             (RatQ.add (RatQ.mul (RatQ.ofNat (r + 1)) (RatQ.mkQ 1 N hN)) (RatQ.mkQ 1 N hN)) := by
            have hnat : RatQ.eqv (RatQ.ofNat (r + 2)) (RatQ.add (RatQ.ofNat (r + 1)) RatQ.one) := by
              show ((r + 2 : Nat) : Int) * ((1 * 1 : Nat) : Int) =
                   (((r + 1 : Nat) : Int) * ((1 : Nat) : Int) + 1 * ((1 : Nat) : Int)) * ((1 : Nat) : Int)
              have hEqN : r + 2 = (r + 1) + 1 := rfl
              rw [hEqN, Int.natCast_add, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
            exact RatQ.eqv_trans (scEqv_mul_congr hnat (RatQ.eqv_refl _))
              (RatQ.eqv_trans (scAdd_mul _ RatQ.one _) (scEqv_add_congr (RatQ.eqv_refl _) (scOne_mul _)))
          exact scLt_of_eqv_left hL hadd
    have hcontra1 := hgt N hN q hall
    have hN1 : RatQ.eqv (RatQ.mul (RatQ.ofNat N) (RatQ.mkQ 1 N hN)) RatQ.one := by
      show ((N : Int) * 1) * ((1 : Nat) : Int) = 1 * ((1 * N : Nat) : Int)
      rw [Int.mul_one, Int.natCast_one, Int.mul_one, Int.one_mul, Nat.one_mul]
    have hgt1 : RatQ.lt RatQ.one (sumFinRatQ q) := scLt_of_eqv_left (RatQ.eqv_symm hN1) hcontra1
    exact False.elim (Int.lt_irrefl _ (RatQ.lt_of_lt_of_le hgt1 hqSum))

/-- Harmonic block lower bound helper: `∑_{i=1}^j 1/(k+i) ≥ j/(k+j)` (Cor. 8). -/
private theorem scHarmonic_add_ge_half (k : Nat) (hk : 0 < k) :
    ∀ j : Nat, RatQ.le (RatQ.mul (RatQ.ofNat j) (RatQ.mkQ 1 (k + j) (Nat.add_pos_left hk j)))
                       (RatQ.sub (scHarmonic (k + j)) (scHarmonic k)) := by
  intro j
  induction j with
  | zero =>
    show RatQ.le (RatQ.mul (RatQ.ofNat 0) _) (RatQ.sub (scHarmonic k) (scHarmonic k))
    exact scLe_of_eqv_right (scLe_of_eqv_left (scZero_mul _) (RatQ.le_refl RatQ.zero))
      (RatQ.eqv_symm (scSub_self (scHarmonic k)))
  | succ r ih =>
    have hmono : RatQ.le (RatQ.mkQ 1 (k + (r + 1)) (Nat.add_pos_left hk (r + 1)))
                         (RatQ.mkQ 1 (k + r) (Nat.add_pos_left hk r)) := by
      show (1 : Int) * ((k + r : Nat) : Int) ≤ (1 : Int) * ((k + (r + 1) : Nat) : Int)
      rw [Int.one_mul, Int.one_mul]
      exact Int.ofNat_le.mpr (Nat.add_le_add_left (Nat.le_succ r) k)
    have hpre : RatQ.le (RatQ.mul (RatQ.ofNat r) (RatQ.mkQ 1 (k + (r + 1)) (Nat.add_pos_left hk (r + 1))))
                        (RatQ.sub (scHarmonic (k + r)) (scHarmonic k)) :=
      RatQ.le_trans
        (RatQ.mul_le_mul_of_nonneg_left hmono (by
          show (0 : Int) * 1 ≤ (r : Int) * 1; rw [Int.zero_mul, Int.mul_one]; exact Int.natCast_nonneg r))
        ih
    have hlast : RatQ.eqv (RatQ.mkQ 1 (k + (r + 1)) (Nat.add_pos_left hk (r + 1)))
                          (scInvNatSucc (k + r)) := by
      show (1 : Int) * ((k + r + 1 : Nat) : Int) = (1 : Int) * ((k + (r + 1) : Nat) : Int)
      rw [Nat.add_assoc]
    have hsum := RatQ.add_le_add hpre (RatQ.le_of_eqv hlast)
    have hL : RatQ.eqv (RatQ.mul (RatQ.ofNat (r + 1)) (RatQ.mkQ 1 (k + (r + 1)) (Nat.add_pos_left hk (r + 1))))
                       (RatQ.add (RatQ.mul (RatQ.ofNat r) (RatQ.mkQ 1 (k + (r + 1)) (Nat.add_pos_left hk (r + 1))))
                                 (RatQ.mkQ 1 (k + (r + 1)) (Nat.add_pos_left hk (r + 1)))) := by
      have hnat : RatQ.eqv (RatQ.ofNat (r + 1)) (RatQ.add (RatQ.ofNat r) RatQ.one) := by
        show ((r + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int) =
             ((r : Int) * ((1 : Nat) : Int) + 1 * ((1 : Nat) : Int)) * ((1 : Nat) : Int)
        rw [Int.natCast_add, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
      exact RatQ.eqv_trans (scEqv_mul_congr hnat (RatQ.eqv_refl _))
        (RatQ.eqv_trans (scAdd_mul _ RatQ.one _) (scEqv_add_congr (RatQ.eqv_refl _) (scOne_mul _)))
    have hR : RatQ.eqv (RatQ.add (RatQ.sub (scHarmonic (k + r)) (scHarmonic k)) (scInvNatSucc (k + r)))
                       (RatQ.sub (scHarmonic (k + (r + 1))) (scHarmonic k)) := by
      have hkEq : k + (r + 1) = (k + r) + 1 := (Nat.add_assoc k r 1).symm
      rw [hkEq]
      show RatQ.eqv (RatQ.add (RatQ.add (scHarmonic (k + r)) (RatQ.neg (scHarmonic k))) (scInvNatSucc (k + r)))
                    (RatQ.add (RatQ.add (scHarmonic (k + r)) (scInvNatSucc (k + r))) (RatQ.neg (scHarmonic k)))
      exact RatQ.eqv_trans (scAdd_assoc (scHarmonic (k + r)) (RatQ.neg (scHarmonic k)) (scInvNatSucc (k + r)))
        (RatQ.eqv_trans (scEqv_add_congr (RatQ.eqv_refl _) (RatQ.add_comm_eqv _ _))
          (RatQ.eqv_symm (scAdd_assoc (scHarmonic (k + r)) (scInvNatSucc (k + r)) (RatQ.neg (scHarmonic k)))))
    exact scLe_of_eqv_right (scLe_of_eqv_left hL hsum) hR

theorem cor8_harmonic_dyadic_divergence (m : Nat) :
    RatQ.le (RatQ.add RatQ.one (RatQ.mul (RatQ.ofNat m) (scMkQ 1 2))) (scHarmonic (2 ^ m)) := by
  induction m with
  | zero => decide
  | succ r ih =>
    have hpowPos : 0 < 2 ^ r := Nat.pow_pos (by decide : 0 < 2)
    have hblk := scHarmonic_add_ge_half (2 ^ r) hpowPos (2 ^ r)
    have hhalf : RatQ.eqv (RatQ.mul (RatQ.ofNat (2 ^ r)) (RatQ.mkQ 1 (2 ^ r + 2 ^ r) (Nat.add_pos_left hpowPos (2 ^ r))))
                          (scMkQ 1 2) := by
      show (((2 ^ r : Nat) : Int) * 1) * ((2 : Nat) : Int) = 1 * ((1 * (2 ^ r + 2 ^ r) : Nat) : Int)
      rw [Int.mul_one, Int.one_mul, Nat.one_mul, Int.natCast_add]
      have h2 : ((2 : Nat) : Int) = 1 + 1 := rfl
      rw [h2, Int.mul_add, Int.mul_one]
    have hstep : RatQ.le (scMkQ 1 2) (RatQ.sub (scHarmonic (2 ^ r + 2 ^ r)) (scHarmonic (2 ^ r))) :=
      scLe_of_eqv_left (RatQ.eqv_symm hhalf) hblk
    have hsum := RatQ.add_le_add ih hstep
    have hpowEq : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hpowEq]
    have hR : RatQ.eqv (RatQ.add (scHarmonic (2 ^ r)) (RatQ.sub (scHarmonic (2 ^ r + 2 ^ r)) (scHarmonic (2 ^ r))))
                       (scHarmonic (2 ^ r + 2 ^ r)) :=
      RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (scSub_add_cancel _ _)
    have hL : RatQ.eqv (RatQ.add RatQ.one (RatQ.mul (RatQ.ofNat (r + 1)) (scMkQ 1 2)))
                       (RatQ.add (RatQ.add RatQ.one (RatQ.mul (RatQ.ofNat r) (scMkQ 1 2))) (scMkQ 1 2)) := by
      have hnat : RatQ.eqv (RatQ.ofNat (r + 1)) (RatQ.add (RatQ.ofNat r) RatQ.one) := by
        show ((r + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int) =
             ((r : Int) * ((1 : Nat) : Int) + 1 * ((1 : Nat) : Int)) * ((1 : Nat) : Int)
        rw [Int.natCast_add, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
      exact RatQ.eqv_trans
        (scEqv_add_congr (RatQ.eqv_refl RatQ.one)
          (RatQ.eqv_trans (scEqv_mul_congr hnat (RatQ.eqv_refl (scMkQ 1 2)))
            (RatQ.eqv_trans (scAdd_mul _ RatQ.one (scMkQ 1 2))
              (scEqv_add_congr (RatQ.eqv_refl _) (scOne_mul (scMkQ 1 2))))))
        (RatQ.eqv_symm (scAdd_assoc RatQ.one _ (scMkQ 1 2)))
    exact scLe_of_eqv_right (scLe_of_eqv_left hL hsum) hR

/-! ### Proposition 9: Minimax Uniform & Harmonic Schedules + Redundancy-Capacity -/

theorem prop9_uniform_sum_one (N : Nat) (hN : 0 < N) :
    RatQ.eqv (sumFinRatQ (uniformSched N hN)) RatQ.one := by
  have h1 := scSumFinRatQ_const N (RatQ.mkQ 1 N hN)
  have h2 : RatQ.eqv (RatQ.mul (RatQ.ofNat N) (RatQ.mkQ 1 N hN)) RatQ.one := by
    show ((N : Int) * 1) * ((1 : Nat) : Int) = 1 * ((1 * N : Nat) : Int)
    rw [Int.mul_one, Int.natCast_one, Int.mul_one, Int.one_mul, Nat.one_mul]
  exact RatQ.eqv_trans h1 h2

theorem prop9_uniform_kl_le_logN {N : Nat} (hN : 0 < N) (L : LogLaw) (pi : Fin N → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i))
    (hpiLe1 : ∀ i, RatQ.le (pi i) RatQ.one)
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one) :
    have hNPos : RatQ.lt RatQ.zero (RatQ.ofNat N) := by
      show (0 : Int) * 1 < (N : Int) * 1; rw [Int.zero_mul, Int.mul_one]; exact Int.natCast_pos.mpr hN
    have huPos : ∀ i : Fin N, RatQ.lt RatQ.zero (uniformSched N hN i) := by
      intro _; show (0 : Int) * (N : Int) < 1 * 1; rw [Int.zero_mul, Int.mul_one]; decide
    RatQ.le (klLog L pi (uniformSched N hN) hpi huPos) (L.fn (RatQ.ofNat N) hNPos) := by
  intro hNPos huPos
  have hinvU : ∀ i : Fin N, RatQ.eqv (RatQ.divPos RatQ.one (uniformSched N hN i) (huPos i)) (RatQ.ofNat N) := by
    intro i
    show (1 * (N : Int)) * ((1 : Nat) : Int) = (N : Int) * ((1 * (1 : Int).toNat : Nat) : Int)
    have h11 : ((1 * (1 : Int).toNat : Nat) : Int) = 1 := rfl
    rw [Int.one_mul, Int.natCast_one, Int.mul_one, h11, Int.mul_one]
  have hce : RatQ.eqv (crossEntropyLog L pi (uniformSched N hN) huPos) (L.fn (RatQ.ofNat N) hNPos) := by
    have h1 := scSumFinRatQ_congr (fun i =>
      scEqv_mul_congr (RatQ.eqv_refl (pi i))
        (L.congr (scDivPos_pos (by decide) (huPos i)) hNPos (hinvU i)))
    exact RatQ.eqv_trans h1
      (RatQ.eqv_trans (scSumFinRatQ_mul_right pi (L.fn (RatQ.ofNat N) hNPos))
        (RatQ.eqv_trans (scEqv_mul_congr hpiSum (RatQ.eqv_refl _)) (scOne_mul _)))
  have hdec := crossEntropy_eqv_entropy_add_kl L pi (uniformSched N hN) hpi huPos
  have hent := entropyLog_nonneg L pi hpi hpiLe1
  have hle := RatQ.add_le_add hent (RatQ.le_refl (klLog L pi (uniformSched N hN) hpi huPos))
  exact scLe_of_eqv_right
    (scLe_of_eqv_left (RatQ.eqv_symm (scZero_add _)) hle)
    (RatQ.eqv_trans (RatQ.eqv_symm hdec) hce)

private theorem sumFinRatQ_invNatSucc_eqv_harmonic (N : Nat) :
    RatQ.eqv (sumFinRatQ (fun k : Fin N => scInvNatSucc k.val)) (scHarmonic N) := by
  induction N with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ k ih =>
    exact scEqv_add_congr ih (RatQ.eqv_refl (scInvNatSucc k))

theorem prop9_harmonic_sum_one (N : Nat) (hN : 0 < N) :
    RatQ.eqv (sumFinRatQ (harmonicSched N hN)) RatQ.one := by
  have hHN := scHarmonic_pos N hN
  have hfac : ∀ k : Fin N,
      RatQ.eqv (harmonicSched N hN k)
               (RatQ.mul (scInvNatSucc k.val) (RatQ.divPos RatQ.one (scHarmonic N) hHN)) := by
    intro k
    have hmul : RatQ.eqv (RatQ.mul (RatQ.mul (scInvNatSucc k.val) (RatQ.divPos RatQ.one (scHarmonic N) hHN)) (scHarmonic N))
                         (scInvNatSucc k.val) :=
      RatQ.eqv_trans (scMul_assoc (scInvNatSucc k.val) _ (scHarmonic N))
        (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl _) (scDivPos_mul_cancel RatQ.one (scHarmonic N) hHN))
          (scMul_one _))
    apply RatQ.le_antisymm_eqv
    · unfold harmonicSched
      rw [RatQ.divPos_le_iff _ _ _ hHN]; exact RatQ.le_of_eqv (RatQ.eqv_symm hmul)
    · unfold harmonicSched
      rw [RatQ.le_divPos_iff _ _ _ hHN]; exact RatQ.le_of_eqv hmul
  have hsum := RatQ.eqv_trans (scSumFinRatQ_congr hfac)
    (RatQ.eqv_trans (scSumFinRatQ_mul_right (fun k : Fin N => scInvNatSucc k.val) (RatQ.divPos RatQ.one (scHarmonic N) hHN))
      (RatQ.eqv_trans (scEqv_mul_congr (sumFinRatQ_invNatSucc_eqv_harmonic N) (RatQ.eqv_refl _))
        (scMul_divPos_cancel RatQ.one (scHarmonic N) hHN)))
  exact hsum

theorem prop9_harmonic_strict_decreasing (N : Nat) (hN : 0 < N)
    (k1 k2 : Fin N) (hlt : k1.val < k2.val) :
    RatQ.lt (harmonicSched N hN k2) (harmonicSched N hN k1) := by
  have hHN := scHarmonic_pos N hN
  have hinvLt : RatQ.lt (scInvNatSucc k2.val) (scInvNatSucc k1.val) := by
    show (1 : Int) * ((k1.val + 1 : Nat) : Int) < (1 : Int) * ((k2.val + 1 : Nat) : Int)
    rw [Int.one_mul, Int.one_mul]
    exact Int.ofNat_lt.mpr (Nat.add_lt_add_right hlt 1)
  have hsubPos : RatQ.lt RatQ.zero (RatQ.sub (scInvNatSucc k1.val) (scInvNatSucc k2.val)) :=
    scSub_pos_of_lt hinvLt
  have hdivPos := scDivPos_pos hsubPos hHN
  have hdiff : RatQ.eqv (RatQ.divPos (RatQ.sub (scInvNatSucc k1.val) (scInvNatSucc k2.val)) (scHarmonic N) hHN)
                        (RatQ.sub (harmonicSched N hN k1) (harmonicSched N hN k2)) := by
    have hmul : RatQ.eqv (RatQ.mul (RatQ.sub (harmonicSched N hN k1) (harmonicSched N hN k2)) (scHarmonic N))
                         (RatQ.sub (scInvNatSucc k1.val) (scInvNatSucc k2.val)) :=
      RatQ.eqv_trans (scSub_mul _ _ (scHarmonic N))
        (scEqv_sub_congr (scDivPos_mul_cancel _ _ hHN) (scDivPos_mul_cancel _ _ hHN))
    apply RatQ.le_antisymm_eqv
    · unfold harmonicSched
      rw [RatQ.divPos_le_iff _ _ _ hHN]; exact RatQ.le_of_eqv (RatQ.eqv_symm hmul)
    · unfold harmonicSched
      rw [RatQ.le_divPos_iff _ _ _ hHN]; exact RatQ.le_of_eqv hmul
  have hadd := RatQ.lt_add_of_pos_right (harmonicSched N hN k2) _ (scLt_of_eqv_right hdivPos hdiff)
  exact scLt_of_eqv_right hadd
    (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (scSub_add_cancel _ _))

/-- Proposition 9(c) Redundancy-Capacity Easy Half:
    For any mixture `π̄_w = ∑_j w_j π_j` and any positive schedule `q`,
    `∑_j w_j KL(π_j || q) = ∑_j w_j KL(π_j || π̄_w) + KL(π̄_w || q) ≥ ∑_j w_j KL(π_j || π̄_w)`. -/
theorem prop9c_redundancy_capacity_lower {M N : Nat} (L : LogLaw)
    (w : Fin M → RatQ) (pis : Fin M → Fin N → RatQ) (q : Fin N → RatQ)
    (hwPos : ∀ j, RatQ.lt RatQ.zero (w j))
    (hwSum : RatQ.eqv (sumFinRatQ w) RatQ.one)
    (hpiPos : ∀ j i, RatQ.lt RatQ.zero (pis j i))
    (hpiSum : ∀ j, RatQ.eqv (sumFinRatQ (pis j)) RatQ.one)
    (hqPos : ∀ i, RatQ.lt RatQ.zero (q i))
    (hqSum : RatQ.le (sumFinRatQ q) RatQ.one) :
    let piBar : Fin N → RatQ := fun i => sumFinRatQ (fun j => RatQ.mul (w j) (pis j i))
    have hBarPos : ∀ i, RatQ.lt RatQ.zero (piBar i) := by
      intro i
      -- Since M > 0 follows from ∑ w = 1, wait: derive M > 0 from hwSum!
      cases M with
      | zero =>
        have h01 : (0 : Int) = 1 := by
          have hs : RatQ.eqv RatQ.zero RatQ.one := hwSum
          exact hs
        exact False.elim (absurd h01 (by decide))
      | succ m =>
        have hterm0 : RatQ.lt RatQ.zero (RatQ.mul (w ⟨m, Nat.lt_succ_self m⟩) (pis ⟨m, Nat.lt_succ_self m⟩ i)) :=
          scMul_pos (hwPos ⟨m, Nat.lt_succ_self m⟩) (hpiPos ⟨m, Nat.lt_succ_self m⟩ i)
        have hpreNonneg : RatQ.le RatQ.zero (sumFinRatQ (fun j : Fin m =>
            RatQ.mul (w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (pis ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i))) :=
          sumFinRatQ_nonneg (fun j => RatQ.mul_nonneg (RatQ.le_of_lt (hwPos _)) (RatQ.le_of_lt (hpiPos _ i)))
        have hsum := RatQ.add_le_add hpreNonneg
          (RatQ.le_refl (RatQ.mul (w ⟨m, Nat.lt_succ_self m⟩) (pis ⟨m, Nat.lt_succ_self m⟩ i)))
        exact RatQ.lt_of_lt_of_le hterm0 (scLe_of_eqv_left (RatQ.eqv_symm (scZero_add _)) hsum)
    RatQ.le
      (sumFinRatQ (fun j => RatQ.mul (w j) (klLog L (pis j) piBar (hpiPos j) hBarPos)))
      (sumFinRatQ (fun j => RatQ.mul (w j) (klLog L (pis j) q (hpiPos j) hqPos))) := by
  intro piBar hBarPos
  -- Identity: ∑_j w_j KL(π_j || q) ≈ ∑_j w_j KL(π_j || π̄_w) + KL(π̄_w || q)
  have hlogSplit : ∀ (j : Fin M) (i : Fin N),
      RatQ.eqv
        (L.fn (RatQ.divPos (pis j i) (q i) (hqPos i)) (scDivPos_pos (hpiPos j i) (hqPos i)))
        (RatQ.add
          (L.fn (RatQ.divPos (pis j i) (piBar i) (hBarPos i)) (scDivPos_pos (hpiPos j i) (hBarPos i)))
          (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i)))) := by
    intro j i
    have hprod : RatQ.eqv
        (RatQ.mul (RatQ.divPos (pis j i) (piBar i) (hBarPos i)) (RatQ.divPos (piBar i) (q i) (hqPos i)))
        (RatQ.divPos (pis j i) (q i) (hqPos i)) := by
      have hmul : RatQ.eqv (RatQ.mul (RatQ.mul (RatQ.divPos (pis j i) (piBar i) (hBarPos i))
                                               (RatQ.divPos (piBar i) (q i) (hqPos i))) (q i))
                           (pis j i) :=
        RatQ.eqv_trans (scMul_assoc _ _ (q i))
          (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl _) (scDivPos_mul_cancel (piBar i) (q i) (hqPos i)))
            (scDivPos_mul_cancel (pis j i) (piBar i) (hBarPos i)))
      apply RatQ.le_antisymm_eqv
      · rw [RatQ.le_divPos_iff (pis j i) (q i) _ (hqPos i)]; exact RatQ.le_of_eqv hmul
      · rw [RatQ.divPos_le_iff (pis j i) (q i) _ (hqPos i)]; exact RatQ.le_of_eqv (RatQ.eqv_symm hmul)
    exact RatQ.eqv_trans (L.congr _ _ (RatQ.eqv_symm hprod)) (L.mul_add _ _ _ _)
  have hKLj : ∀ j : Fin M,
      RatQ.eqv (klLog L (pis j) q (hpiPos j) hqPos)
               (RatQ.add (klLog L (pis j) piBar (hpiPos j) hBarPos)
                         (sumFinRatQ (fun i => RatQ.mul (pis j i)
                           (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i)))))) := fun j =>
    RatQ.eqv_trans
      (scSumFinRatQ_congr (fun i => RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl _) (hlogSplit j i)) (scMul_add _ _ _)))
      (scSumFinRatQ_add _ _)
  have htot :
      RatQ.eqv
        (sumFinRatQ (fun j => RatQ.mul (w j) (klLog L (pis j) q (hpiPos j) hqPos)))
        (RatQ.add
          (sumFinRatQ (fun j => RatQ.mul (w j) (klLog L (pis j) piBar (hpiPos j) hBarPos)))
          (klLog L piBar q hBarPos hqPos)) := by
    have h1 := RatQ.eqv_trans
      (scSumFinRatQ_congr (fun j => RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl (w j)) (hKLj j)) (scMul_add (w j) _ _)))
      (scSumFinRatQ_add _ _)
    have h2 : RatQ.eqv
        (sumFinRatQ (fun j => RatQ.mul (w j) (sumFinRatQ (fun i => RatQ.mul (pis j i)
          (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i)))))))
        (klLog L piBar q hBarPos hqPos) := by
      have hpush : ∀ j : Fin M,
          RatQ.eqv
            (RatQ.mul (w j) (sumFinRatQ (fun i => RatQ.mul (pis j i)
              (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i))))))
            (sumFinRatQ (fun i => RatQ.mul (RatQ.mul (w j) (pis j i))
              (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i))))) := fun j =>
        RatQ.eqv_trans (RatQ.eqv_symm (scSumFinRatQ_mul_left (w j) _))
          (scSumFinRatQ_congr (fun i => RatQ.eqv_symm (scMul_assoc (w j) (pis j i) _)))
      exact RatQ.eqv_trans (scSumFinRatQ_congr hpush)
        (RatQ.eqv_trans (scSumFinRatQ_swap _)
          (scSumFinRatQ_congr (fun i => scSumFinRatQ_mul_right (fun j => RatQ.mul (w j) (pis j i)) _)))
    exact RatQ.eqv_trans h1 (scEqv_add_congr (RatQ.eqv_refl _) h2)
  -- Show ∑ piBar = 1 so Gibbs gives KL(piBar || q) ≥ 0
  have hBarSum : RatQ.eqv (sumFinRatQ piBar) RatQ.one :=
    RatQ.eqv_trans (RatQ.eqv_symm (scSumFinRatQ_swap (fun j i => RatQ.mul (w j) (pis j i))))
      (RatQ.eqv_trans
        (scSumFinRatQ_congr (fun j => RatQ.eqv_trans (scSumFinRatQ_mul_left (w j) (pis j))
          (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl (w j)) (hpiSum j)) (scMul_one (w j)))))
        hwSum)
  have hklNN : RatQ.le RatQ.zero (klLog L piBar q hBarPos hqPos) :=
    gibbs_kl_nonneg L piBar q hBarPos hqPos
      ⟨fun i => RatQ.le_of_lt (hBarPos i), hBarSum, hqPos, hqSum⟩
  have hle := RatQ.add_le_add
    (RatQ.le_refl (sumFinRatQ (fun j => RatQ.mul (w j) (klLog L (pis j) piBar (hpiPos j) hBarPos))))
    hklNN
  exact scLe_of_eqv_right (scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero _)) hle) (RatQ.eqv_symm htot)

/-! ### Theorem 10: Learned Laplace-Smoothed Schedule (Exact `RatQ` Validity Under Adversarial Counts) -/

private theorem sumFinRatQ_counts_plus_one {N : Nat} (counts : Fin N → Nat) :
    RatQ.eqv (sumFinRatQ (fun k : Fin N => RatQ.ofNat (counts k + 1)))
             (RatQ.ofNat (countSumNat counts + N)) := by
  induction N with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ r ih =>
    have hsub := ih (fun i => counts ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hnat : RatQ.eqv
        (RatQ.add (RatQ.ofNat (countSumNat (fun i : Fin r => counts ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + r))
                  (RatQ.ofNat (counts ⟨r, Nat.lt_succ_self r⟩ + 1)))
        (RatQ.ofNat ((countSumNat (fun i : Fin r => counts ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                      counts ⟨r, Nat.lt_succ_self r⟩) + (r + 1))) := by
      show ((((countSumNat (fun i : Fin r => counts ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + r : Nat) : Int) * 1 +
            ((counts ⟨r, Nat.lt_succ_self r⟩ + 1 : Nat) : Int) * 1) * 1) =
           (((countSumNat (fun i : Fin r => counts ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
              counts ⟨r, Nat.lt_succ_self r⟩ + (r + 1) : Nat) : Int) * ((1 * 1 : Nat) : Int))
      rw [Int.mul_one, Int.mul_one, Int.mul_one, Nat.mul_one, Int.natCast_one, Int.mul_one]
      have hNatEq :
          (countSumNat (fun i : Fin r => counts ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + r) +
          (counts ⟨r, Nat.lt_succ_self r⟩ + 1) =
          (countSumNat (fun i : Fin r => counts ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
           counts ⟨r, Nat.lt_succ_self r⟩) + (r + 1) := by
        let a := countSumNat (fun i : Fin r => counts ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        let b := counts ⟨r, Nat.lt_succ_self r⟩
        show (a + r) + (b + 1) = (a + b) + (r + 1)
        rw [Nat.add_assoc a r (b + 1), ← Nat.add_assoc r b 1, Nat.add_comm r b,
            Nat.add_assoc b r 1, ← Nat.add_assoc a b (r + 1)]
      rw [← Int.natCast_add, hNatEq]
    exact RatQ.eqv_trans (scEqv_add_congr hsub (RatQ.eqv_refl _)) hnat

/-- Theorem 10 (Strict Positive Floor): `q̂_k ≥ ε / N > 0` for EVERY count vector `counts`. -/
theorem thm10_learned_sched_ge_floor {N : Nat} (hN : 0 < N) {eps : RatQ}
    (heps0 : RatQ.lt RatQ.zero eps) (heps1 : RatQ.le eps RatQ.one)
    (counts : Fin N → Nat) (k : Fin N) :
    RatQ.lt RatQ.zero (RatQ.mul eps (RatQ.mkQ 1 N hN)) ∧
    RatQ.le (RatQ.mul eps (RatQ.mkQ 1 N hN)) (learnedSched N hN eps counts k) := by
  have h1NPos : RatQ.lt RatQ.zero (RatQ.mkQ 1 N hN) := by
    show (0 : Int) * (N : Int) < 1 * 1; rw [Int.zero_mul, Int.mul_one]; decide
  have h1me : RatQ.le RatQ.zero (RatQ.sub RatQ.one eps) := (scSub_nonneg_iff eps RatQ.one).mpr heps1
  have hlap0 : RatQ.le RatQ.zero (RatQ.mkQ ((counts k + 1 : Nat) : Int) (countSumNat counts + N)
      (Nat.add_pos_right _ hN)) := by
    show (0 : Int) * _ ≤ ((counts k + 1 : Nat) : Int) * 1
    rw [Int.zero_mul, Int.mul_one]
    exact Int.natCast_nonneg _
  have hterm0 := RatQ.mul_nonneg h1me hlap0
  have hadd := RatQ.add_le_add hterm0 (RatQ.le_refl (RatQ.mul eps (RatQ.mkQ 1 N hN)))
  exact ⟨scMul_pos heps0 h1NPos, scLe_of_eqv_left (RatQ.eqv_symm (scZero_add _)) hadd⟩

/-- Theorem 10 (Exact Normalization for Arbitrary / Adversarial Counts):
    `∑_{k=0}^{N-1} q̂_k ≈ 1` for ANY counts `(c_0, ..., c_{N-1})`. -/
theorem thm10_learned_sched_sum_one {N : Nat} (hN : 0 < N) (eps : RatQ) (counts : Fin N → Nat) :
    RatQ.eqv (sumFinRatQ (learnedSched N hN eps counts)) RatQ.one := by
  let m := countSumNat counts
  have hden : 0 < m + N := Nat.add_pos_right m hN
  have hlapSum : RatQ.eqv
      (sumFinRatQ (fun k : Fin N => RatQ.mkQ ((counts k + 1 : Nat) : Int) (m + N) hden))
      RatQ.one := by
    have hfac : ∀ k : Fin N,
        RatQ.eqv (RatQ.mkQ ((counts k + 1 : Nat) : Int) (m + N) hden)
                 (RatQ.mul (RatQ.ofNat (counts k + 1)) (RatQ.mkQ 1 (m + N) hden)) := by
      intro k
      show ((counts k + 1 : Nat) : Int) * ((1 * (m + N) : Nat) : Int) =
           (((counts k + 1 : Nat) : Int) * 1) * ((m + N : Nat) : Int)
      rw [Nat.one_mul, Int.mul_one]
    have hmN1 : RatQ.eqv (RatQ.mul (RatQ.ofNat (m + N)) (RatQ.mkQ 1 (m + N) hden)) RatQ.one := by
      show ((m + N : Nat) : Int) * 1 * ((1 : Nat) : Int) = 1 * ((1 * (m + N) : Nat) : Int)
      rw [Int.mul_one, Int.natCast_one, Int.mul_one, Int.one_mul, Nat.one_mul]
    exact RatQ.eqv_trans (scSumFinRatQ_congr hfac)
      (RatQ.eqv_trans (scSumFinRatQ_mul_right _ (RatQ.mkQ 1 (m + N) hden))
        (RatQ.eqv_trans (scEqv_mul_congr (sumFinRatQ_counts_plus_one counts) (RatQ.eqv_refl _)) hmN1))
  have h1 := scSumFinRatQ_add
    (fun k : Fin N => RatQ.mul (RatQ.sub RatQ.one eps) (RatQ.mkQ ((counts k + 1 : Nat) : Int) (m + N) hden))
    (fun _ : Fin N => RatQ.mul eps (RatQ.mkQ 1 N hN))
  have hA : RatQ.eqv
      (sumFinRatQ (fun k : Fin N => RatQ.mul (RatQ.sub RatQ.one eps) (RatQ.mkQ ((counts k + 1 : Nat) : Int) (m + N) hden)))
      (RatQ.sub RatQ.one eps) :=
    RatQ.eqv_trans (scSumFinRatQ_mul_left (RatQ.sub RatQ.one eps) _)
      (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl _) hlapSum) (scMul_one _))
  have hB : RatQ.eqv (sumFinRatQ (fun _ : Fin N => RatQ.mul eps (RatQ.mkQ 1 N hN))) eps :=
    RatQ.eqv_trans (scSumFinRatQ_mul_left eps (uniformSched N hN))
      (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl eps) (prop9_uniform_sum_one N hN)) (scMul_one eps))
  exact RatQ.eqv_trans h1
    (RatQ.eqv_trans (scEqv_add_congr hA hB) (scSub_add_cancel RatQ.one eps))

/-- Theorem 10(a) (Adversarial-Count-Proof Lineage Validity):
    Spending `α · q̂_k` preserves `LineageSpendingSpec α q̂` regardless of adversarial counts! -/
theorem thm10a_adversarial_counts_lineage_valid {N : Nat} (hN : 0 < N) {alpha eps : RatQ}
    (halpha : RatQ.le RatQ.zero alpha)
    (heps0 : RatQ.lt RatQ.zero eps) (heps1 : RatQ.le eps RatQ.one)
    (counts : Fin N → Nat) :
    LineageSpendingSpec alpha (learnedSched N hN eps counts) :=
  SkillCert.Proofs.LineageELond.prop3_lineage_spending_sum_le_alpha halpha
    (fun k => RatQ.le_of_lt (RatQ.lt_of_lt_of_le
      (thm10_learned_sched_ge_floor hN heps0 heps1 counts k).1
      (thm10_learned_sched_ge_floor hN heps0 heps1 counts k).2))
    (RatQ.le_of_eqv (thm10_learned_sched_sum_one hN eps counts))

/-- Theorem 10(b) Pathwise KL Ceiling: for EVERY count vector `counts`,
    `KL(π || q̂) ≤ log(N / ε) - H(π) ≤ log(N / ε)`. -/
theorem thm10b_pathwise_kl_ceiling {N : Nat} (hN : 0 < N) (L : LogLaw)
    {eps : RatQ} (heps0 : RatQ.lt RatQ.zero eps) (heps1 : RatQ.le eps RatQ.one)
    (counts : Fin N → Nat) (pi : Fin N → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i))
    (hpiLe1 : ∀ i, RatQ.le (pi i) RatQ.one)
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one) :
    have hqPos : ∀ k, RatQ.lt RatQ.zero (learnedSched N hN eps counts k) := fun k =>
      RatQ.lt_of_lt_of_le
        (thm10_learned_sched_ge_floor hN heps0 heps1 counts k).1
        (thm10_learned_sched_ge_floor hN heps0 heps1 counts k).2
    have hNEpsPos : RatQ.lt RatQ.zero (RatQ.divPos (RatQ.ofNat N) eps heps0) := by
      have hNPos : RatQ.lt RatQ.zero (RatQ.ofNat N) := by
        show (0 : Int) * 1 < (N : Int) * 1; rw [Int.zero_mul, Int.mul_one]; exact Int.natCast_pos.mpr hN
      exact scDivPos_pos hNPos heps0
    RatQ.le (klLog L pi (learnedSched N hN eps counts) hpi hqPos)
            (L.fn (RatQ.divPos (RatQ.ofNat N) eps heps0) hNEpsPos) := by
  intro hqPos hNEpsPos
  -- Pointwise 1/q̂_k ≤ N/ε
  have hpt : ∀ k : Fin N,
      RatQ.le (RatQ.divPos RatQ.one (learnedSched N hN eps counts k) (hqPos k))
              (RatQ.divPos (RatQ.ofNat N) eps heps0) := by
    intro k
    have hfl := thm10_learned_sched_ge_floor hN heps0 heps1 counts k
    have h1 := scOne_divPos_anti hfl.1 (hqPos k) hfl.2
    have hEq : RatQ.eqv (RatQ.divPos RatQ.one (RatQ.mul eps (RatQ.mkQ 1 N hN)) hfl.1)
                        (RatQ.divPos (RatQ.ofNat N) eps heps0) := by
      have hmul : RatQ.eqv (RatQ.mul (RatQ.divPos (RatQ.ofNat N) eps heps0) (RatQ.mul eps (RatQ.mkQ 1 N hN))) RatQ.one := by
        have s1 := RatQ.eqv_symm (scMul_assoc (RatQ.divPos (RatQ.ofNat N) eps heps0) eps (RatQ.mkQ 1 N hN))
        have s2 := scEqv_mul_congr (scDivPos_mul_cancel (RatQ.ofNat N) eps heps0) (RatQ.eqv_refl (RatQ.mkQ 1 N hN))
        have s3 : RatQ.eqv (RatQ.mul (RatQ.ofNat N) (RatQ.mkQ 1 N hN)) RatQ.one := by
          show ((N : Int) * 1) * ((1 : Nat) : Int) = 1 * ((1 * N : Nat) : Int)
          rw [Int.mul_one, Int.natCast_one, Int.mul_one, Int.one_mul, Nat.one_mul]
        exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 s3)
      apply RatQ.le_antisymm_eqv
      · rw [RatQ.divPos_le_iff RatQ.one _ _ hfl.1]; exact RatQ.le_of_eqv (RatQ.eqv_symm hmul)
      · rw [RatQ.le_divPos_iff RatQ.one _ _ hfl.1]; exact RatQ.le_of_eqv hmul
    exact scLe_of_eqv_right h1 hEq
  have hceLe : RatQ.le (crossEntropyLog L pi (learnedSched N hN eps counts) hqPos)
                       (L.fn (RatQ.divPos (RatQ.ofNat N) eps heps0) hNEpsPos) := by
    have hsum := scSumFinRatQ_le_sum (fun k =>
      RatQ.mul_le_mul_of_nonneg_left
        (L.mono (scDivPos_pos (by decide) (hqPos k)) hNEpsPos (hpt k))
        (RatQ.le_of_lt (hpi k)))
    have hR : RatQ.eqv (sumFinRatQ (fun k => RatQ.mul (pi k) (L.fn (RatQ.divPos (RatQ.ofNat N) eps heps0) hNEpsPos)))
                       (L.fn (RatQ.divPos (RatQ.ofNat N) eps heps0) hNEpsPos) :=
      RatQ.eqv_trans (scSumFinRatQ_mul_right pi _)
        (RatQ.eqv_trans (scEqv_mul_congr hpiSum (RatQ.eqv_refl _)) (scOne_mul _))
    exact scLe_of_eqv_right hsum hR
  have hdec := crossEntropy_eqv_entropy_add_kl L pi (learnedSched N hN eps counts) hpi hqPos
  have hent := entropyLog_nonneg L pi hpi hpiLe1
  have hle := RatQ.add_le_add hent (RatQ.le_refl (klLog L pi (learnedSched N hN eps counts) hpi hqPos))
  exact RatQ.le_trans
    (scLe_of_eqv_right (scLe_of_eqv_left (RatQ.eqv_symm (scZero_add _)) hle) (RatQ.eqv_symm hdec))
    hceLe

/-! ### Theorem 11: Level-Tuned Geometric Grid & Mixture Supermartingale Preservation -/

/-- Theorem 11: `ρ = L / (L + 1) ∈ (0, 1)` for every `L > 0`. -/
theorem thm11_gridRho_in_unit_open {L : RatQ} (hL : RatQ.lt RatQ.zero L) :
    RatQ.lt RatQ.zero (gridRho L hL) ∧ RatQ.lt (gridRho L hL) RatQ.one := by
  have hL1 : RatQ.lt RatQ.zero (RatQ.add L RatQ.one) := by
    have h1 : RatQ.le RatQ.zero RatQ.one := by decide
    exact RatQ.lt_of_lt_of_le hL
      (scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero L)) (RatQ.add_le_add (RatQ.le_refl L) h1))
  refine ⟨scDivPos_pos hL hL1, ?_⟩
  have hlt1 : RatQ.lt L (RatQ.add L RatQ.one) := RatQ.lt_add_of_pos_right L RatQ.one (by decide)
  have hsubPos : RatQ.lt RatQ.zero (RatQ.sub (RatQ.add L RatQ.one) L) :=
    scSub_pos_of_lt hlt1
  have hqPos := scDivPos_pos hsubPos hL1
  have hdiff : RatQ.eqv (RatQ.divPos (RatQ.sub (RatQ.add L RatQ.one) L) (RatQ.add L RatQ.one) hL1)
                        (RatQ.sub RatQ.one (gridRho L hL)) := by
    have hmul : RatQ.eqv (RatQ.mul (RatQ.sub RatQ.one (gridRho L hL)) (RatQ.add L RatQ.one))
                         (RatQ.sub (RatQ.add L RatQ.one) L) :=
      RatQ.eqv_trans (scSub_mul RatQ.one (gridRho L hL) (RatQ.add L RatQ.one))
        (scEqv_sub_congr (scOne_mul _) (scDivPos_mul_cancel L (RatQ.add L RatQ.one) hL1))
    apply RatQ.le_antisymm_eqv
    · rw [RatQ.divPos_le_iff _ _ _ hL1]; exact RatQ.le_of_eqv (RatQ.eqv_symm hmul)
    · rw [RatQ.le_divPos_iff _ _ _ hL1]; exact RatQ.le_of_eqv hmul
  have hadd := RatQ.lt_add_of_pos_right (gridRho L hL) _ (scLt_of_eqv_right hqPos hdiff)
  exact scLt_of_eqv_right hadd (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (scSub_add_cancel RatQ.one _))

/-- Theorem 11: Every grid bet `λ_j = ρ^{j+1} / m_0` is strictly positive and strictly admissible (`0 < λ_j < 1/m_0`). -/
theorem thm11_gridLam_strictly_admissible {L m0 : RatQ}
    (hL : RatQ.lt RatQ.zero L) (hm0 : RatQ.lt RatQ.zero m0) (j : Nat) :
    RatQ.lt RatQ.zero (gridLam L m0 hL hm0 j) ∧
    RatQ.lt (RatQ.mul (gridLam L m0 hL hm0 j) m0) RatQ.one ∧
    AdmissibleBetSpec (gridLam L m0 hL hm0 j) m0 := by
  have hrho := thm11_gridRho_in_unit_open hL
  have hpowPos : RatQ.lt RatQ.zero (scPow (gridRho L hL) (j + 1)) := scPow_pos hrho.1 (j + 1)
  have hpowLt1 : RatQ.lt (scPow (gridRho L hL) (j + 1)) RatQ.one := by
    have hjLe : RatQ.le (scPow (gridRho L hL) j) RatQ.one :=
      scPow_le_one (RatQ.le_of_lt hrho.1) (RatQ.le_of_lt hrho.2) j
    have hmul : RatQ.le (scPow (gridRho L hL) (j + 1)) (gridRho L hL) :=
      scLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_left hjLe (RatQ.le_of_lt hrho.1)) (scMul_one _)
    exact RatQ.lt_of_le_of_lt hmul hrho.2
  have hlamPos : RatQ.lt RatQ.zero (gridLam L m0 hL hm0 j) := scDivPos_pos hpowPos hm0
  have hmulEq : RatQ.eqv (RatQ.mul (gridLam L m0 hL hm0 j) m0) (scPow (gridRho L hL) (j + 1)) :=
    scDivPos_mul_cancel _ m0 hm0
  have hmulLt1 : RatQ.lt (RatQ.mul (gridLam L m0 hL hm0 j) m0) RatQ.one :=
    scLt_of_eqv_left hmulEq hpowLt1
  exact ⟨hlamPos, hmulLt1, RatQ.le_of_lt hlamPos, RatQ.le_of_lt hmulLt1⟩

/-- Theorem 11(a) (Convex Mixture Preserves Supermartingale Property):
    If each component `K^{(j)}` satisfies `SupermartingaleStepSpec K_prev^{(j)} K_nextExp^{(j)}`
    and `w_j ≥ 0`, then `M = ∑ w_j K^{(j)}` satisfies `SupermartingaleStepSpec M_prev M_nextExp`! -/
theorem thm11a_mixture_preserves_supermartingale {M : Nat}
    (w kPrev kNextExp : Fin M → RatQ)
    (hw : ∀ j, RatQ.le RatQ.zero (w j))
    (hcomp : ∀ j, SupermartingaleStepSpec (kPrev j) (kNextExp j)) :
    SupermartingaleStepSpec (mixtureWealth w kPrev) (mixtureWealth w kNextExp) := by
  refine ⟨sumFinRatQ_nonneg (fun j => RatQ.mul_nonneg (hw j) (hcomp j).1), ?_⟩
  exact scSumFinRatQ_le_sum (fun j => RatQ.mul_le_mul_of_nonneg_left (hcomp j).2 (hw j))

/-- Theorem 11(b) (Component Dominance): For nonnegative mixture weights and nonnegative wealths,
    `M_n ≥ w_{j*} · K_n^{(j*)}` for any index `j*`. -/
theorem thm11b_mixture_dominates_component {M : Nat}
    (w wealths : Fin M → RatQ)
    (hw : ∀ j, RatQ.le RatQ.zero (w j))
    (hk : ∀ j, RatQ.le RatQ.zero (wealths j)) (jStar : Fin M) :
    RatQ.le (RatQ.mul (w jStar) (wealths jStar)) (mixtureWealth w wealths) := by
  have haux : ∀ (m : Nat) (f : Fin m → RatQ) (hf : ∀ i, RatQ.le RatQ.zero (f i)) (idx : Fin m),
      RatQ.le (f idx) (sumFinRatQ f) := by
    intro m
    induction m with
    | zero => intro _ _ idx; exact False.elim (Nat.not_lt_zero idx.val idx.isLt)
    | succ r ih =>
      intro f hf idx
      by_cases heq : idx.val = r
      · have hidx : idx = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext heq
        rw [hidx]
        have hpre := sumFinRatQ_nonneg (fun i : Fin r => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        exact scLe_of_eqv_left (RatQ.eqv_symm (scZero_add _))
          (RatQ.add_le_add hpre (RatQ.le_refl _))
      · have hlt : idx.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp idx.isLt) heq
        have hrec := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                       (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨idx.val, hlt⟩
        have hlast := hf ⟨r, Nat.lt_succ_self r⟩
        exact RatQ.le_trans hrec
          (scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero _)) (RatQ.add_le_add (RatQ.le_refl _) hlast))
  exact haux M (fun j => RatQ.mul (w j) (wealths j)) (fun j => RatQ.mul_nonneg (hw j) (hk j)) jStar

/-- Theorem 11(b) (Grid Resolution Bracket): If `ρ^{j+1} ≤ m_0 · λ* ≤ ρ^j`, then `ρ · λ* ≤ λ_j ≤ λ*`. -/
theorem thm11b_grid_resolution_bracket {L m0 lamStar : RatQ}
    (hL : RatQ.lt RatQ.zero L) (hm0 : RatQ.lt RatQ.zero m0) (j : Nat)
    (hLo : RatQ.le (scPow (gridRho L hL) (j + 1)) (RatQ.mul m0 lamStar))
    (hHi : RatQ.le (RatQ.mul m0 lamStar) (scPow (gridRho L hL) j)) :
    RatQ.le (RatQ.mul (gridRho L hL) lamStar) (gridLam L m0 hL hm0 j) ∧
    RatQ.le (gridLam L m0 hL hm0 j) lamStar := by
  have hrho0 : RatQ.le RatQ.zero (gridRho L hL) := RatQ.le_of_lt (thm11_gridRho_in_unit_open hL).1
  refine ⟨?_, ?_⟩
  · unfold gridLam
    rw [RatQ.le_divPos_iff _ m0 _ hm0]
    have hmul := RatQ.mul_le_mul_of_nonneg_left hHi hrho0
    have hL1 : RatQ.eqv (RatQ.mul (RatQ.mul (gridRho L hL) lamStar) m0)
                        (RatQ.mul (gridRho L hL) (RatQ.mul m0 lamStar)) :=
      RatQ.eqv_trans (scMul_assoc (gridRho L hL) lamStar m0)
        (scEqv_mul_congr (RatQ.eqv_refl _) (RatQ.mul_comm_eqv lamStar m0))
    exact scLe_of_eqv_left hL1 hmul
  · unfold gridLam
    rw [RatQ.divPos_le_iff _ m0 lamStar hm0]
    exact scLe_of_eqv_right hLo (RatQ.mul_comm_eqv m0 lamStar)

/-! ### Proposition 9(d) Non-Increasing Bound, Theorem 10(b) Poisoned Dominance, Theorem 11(a) Floor & `RatInterval` Bridges -/

private theorem prefix_nonincreasing_le_sum {N : Nat} (pi : Fin N → RatQ)
    (hnonneg : ∀ i : Fin N, RatQ.le RatQ.zero (pi i))
    (hanti : ∀ (i j : Fin N), i.val ≤ j.val → RatQ.le (pi j) (pi i))
    (k : Fin N) :
    RatQ.le (RatQ.mul (RatQ.ofNat (k.val + 1)) (pi k)) (sumFinRatQ pi) := by
  have haux : ∀ (m : Nat) (f : Fin m → RatQ)
      (hnn : ∀ i, RatQ.le RatQ.zero (f i))
      (ha : ∀ (i j : Fin m), i.val ≤ j.val → RatQ.le (f j) (f i))
      (idx : Fin m),
      RatQ.le (RatQ.mul (RatQ.ofNat (idx.val + 1)) (f idx)) (sumFinRatQ f) := by
    intro m
    induction m with
    | zero => intro _ _ _ idx; exact False.elim (Nat.not_lt_zero idx.val idx.isLt)
    | succ r ih =>
      intro f hnn ha idx
      by_cases heq : idx.val = r
      · have hidx : idx = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext heq
        rw [hidx]
        have hpre : RatQ.le (RatQ.mul (RatQ.ofNat r) (f ⟨r, Nat.lt_succ_self r⟩))
                            (sumFinRatQ (fun i : Fin r => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
          have hconst := scSumFinRatQ_const r (f ⟨r, Nat.lt_succ_self r⟩)
          have hle := scSumFinRatQ_le_sum (fun i : Fin r =>
            ha ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Nat.le_of_lt i.isLt))
          exact scLe_of_eqv_left (RatQ.eqv_symm hconst) hle
        have hsum := RatQ.add_le_add hpre (RatQ.le_refl (f ⟨r, Nat.lt_succ_self r⟩))
        have hL : RatQ.eqv (RatQ.mul (RatQ.ofNat (r + 1)) (f ⟨r, Nat.lt_succ_self r⟩))
                           (RatQ.add (RatQ.mul (RatQ.ofNat r) (f ⟨r, Nat.lt_succ_self r⟩)) (f ⟨r, Nat.lt_succ_self r⟩)) := by
          have hnat : RatQ.eqv (RatQ.ofNat (r + 1)) (RatQ.add (RatQ.ofNat r) RatQ.one) := by
            show ((r + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int) =
                 ((r : Int) * ((1 : Nat) : Int) + 1 * ((1 : Nat) : Int)) * ((1 : Nat) : Int)
            rw [Int.natCast_add, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
          exact RatQ.eqv_trans (scEqv_mul_congr hnat (RatQ.eqv_refl _))
            (RatQ.eqv_trans (scAdd_mul _ RatQ.one _) (scEqv_add_congr (RatQ.eqv_refl _) (scOne_mul _)))
        exact scLe_of_eqv_left hL hsum
      · have hlt : idx.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp idx.isLt) heq
        have hrec := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                       (fun i => hnn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                       (fun i j hij => ha ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij)
                       ⟨idx.val, hlt⟩
        have hlast := hnn ⟨r, Nat.lt_succ_self r⟩
        exact RatQ.le_trans hrec
          (scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero _)) (RatQ.add_le_add (RatQ.le_refl _) hlast))
  exact haux N pi hnonneg hanti k

/-- Proposition 9(d) Monotone-Class Minimax Excess Bound:
    For EVERY non-increasing distribution `π ∈ Π_N^↓`, the harmonic schedule `q_k = 1 / ((k+1) H_N)`
    satisfies `KL(π || q^{harm}) ≤ log(H_N)`. -/
theorem prop9d_harmonic_nonincreasing_kl_le_logH {N : Nat} (hN : 0 < N) (L : LogLaw)
    (pi : Fin N → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i))
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one)
    (hanti : ∀ (i j : Fin N), i.val ≤ j.val → RatQ.le (pi j) (pi i)) :
    have hqPos : ∀ k : Fin N, RatQ.lt RatQ.zero (harmonicSched N hN k) := by
      intro k
      unfold harmonicSched
      have hinvPos : RatQ.lt RatQ.zero (scInvNatSucc k.val) := by
        show (0 : Int) * ((k.val + 1 : Nat) : Int) < 1 * 1
        rw [Int.zero_mul, Int.mul_one]; decide
      exact scDivPos_pos hinvPos (scHarmonic_pos N hN)
    RatQ.le (klLog L pi (harmonicSched N hN) hpi hqPos)
            (L.fn (scHarmonic N) (scHarmonic_pos N hN)) := by
  intro hqPos
  have hHN := scHarmonic_pos N hN
  have hpt : ∀ k : Fin N,
      RatQ.le (RatQ.divPos (pi k) (harmonicSched N hN k) (hqPos k)) (scHarmonic N) := by
    intro k
    rw [RatQ.divPos_le_iff (pi k) (harmonicSched N hN k) (scHarmonic N) (hqPos k)]
    have hprod : RatQ.eqv (RatQ.mul (scHarmonic N) (harmonicSched N hN k)) (scInvNatSucc k.val) := by
      unfold harmonicSched
      exact scMul_divPos_cancel (scInvNatSucc k.val) (scHarmonic N) hHN
    -- (k+1) * pi k ≤ ∑ pi ≈ 1, so pi k ≤ 1 / (k+1) = scInvNatSucc k.val
    have hpref := scLe_of_eqv_right
      (prefix_nonincreasing_le_sum pi (fun i => RatQ.le_of_lt (hpi i)) hanti k) hpiSum
    have hkPos : RatQ.lt RatQ.zero (RatQ.ofNat (k.val + 1)) := by
      show (0 : Int) * 1 < ((k.val + 1 : Nat) : Int) * 1
      rw [Int.zero_mul, Int.mul_one]; exact Int.natCast_pos.mpr (Nat.zero_lt_succ k.val)
    have hinvLe : RatQ.le (pi k) (scInvNatSucc k.val) := by
      have hmul : RatQ.le (RatQ.mul (scInvNatSucc k.val) (RatQ.mul (RatQ.ofNat (k.val + 1)) (pi k)))
                          (RatQ.mul (scInvNatSucc k.val) RatQ.one) :=
        RatQ.mul_le_mul_of_nonneg_left hpref (by
          show (0 : Int) * ((k.val + 1 : Nat) : Int) ≤ 1 * 1
          rw [Int.zero_mul, Int.mul_one]; decide)
      have hcancel : RatQ.eqv (RatQ.mul (scInvNatSucc k.val) (RatQ.ofNat (k.val + 1))) RatQ.one := by
        show (1 * ((k.val + 1 : Nat) : Int)) * 1 = 1 * (((k.val + 1) * 1 : Nat) : Int)
        rw [Int.one_mul, Int.mul_one, Int.one_mul, Nat.mul_one]
      have hL : RatQ.eqv (RatQ.mul (scInvNatSucc k.val) (RatQ.mul (RatQ.ofNat (k.val + 1)) (pi k))) (pi k) :=
        RatQ.eqv_trans (RatQ.eqv_symm (scMul_assoc (scInvNatSucc k.val) (RatQ.ofNat (k.val + 1)) (pi k)))
          (RatQ.eqv_trans (scEqv_mul_congr hcancel (RatQ.eqv_refl (pi k))) (scOne_mul (pi k)))
      exact scLe_of_eqv_right (scLe_of_eqv_left (RatQ.eqv_symm hL) hmul) (scMul_one _)
    exact scLe_of_eqv_right hinvLe (RatQ.eqv_symm hprod)
  have hsum := scSumFinRatQ_le_sum (fun k =>
    RatQ.mul_le_mul_of_nonneg_left
      (L.mono (scDivPos_pos (hpi k) (hqPos k)) hHN (hpt k))
      (RatQ.le_of_lt (hpi k)))
  have hR : RatQ.eqv (sumFinRatQ (fun k => RatQ.mul (pi k) (L.fn (scHarmonic N) hHN)))
                     (L.fn (scHarmonic N) hHN) :=
    RatQ.eqv_trans (scSumFinRatQ_mul_right pi _)
      (RatQ.eqv_trans (scEqv_mul_congr hpiSum (RatQ.eqv_refl _)) (scOne_mul _))
  exact scLe_of_eqv_right hsum hR

/-- Theorem 10(b) Poisoned-Count Dominance: if honest counts `b_k ≤ c_k` and total counts `m_c ≤ m_h + r`,
    then `q̂_k(c) ≥ (1 - ε)(b_k + 1) / (m_h + r + N)` on every sample! -/
theorem thm10b_poisoned_counts_dominance {N : Nat} (hN : 0 < N)
    {eps : RatQ} (heps0 : RatQ.le RatQ.zero eps) (heps1 : RatQ.le eps RatQ.one)
    (b c : Fin N → Nat) (mh r : Nat)
    (hbk : ∀ k, b k ≤ c k) (hm : countSumNat c ≤ mh + r) (k : Fin N) :
    have hden : 0 < mh + r + N := Nat.add_pos_right (mh + r) hN
    RatQ.le (RatQ.mul (RatQ.sub RatQ.one eps) (RatQ.mkQ ((b k + 1 : Nat) : Int) (mh + r + N) hden))
            (learnedSched N hN eps c k) := by
  intro hden
  have h1me : RatQ.le RatQ.zero (RatQ.sub RatQ.one eps) := (scSub_nonneg_iff eps RatQ.one).mpr heps1
  have hfrac : RatQ.le (RatQ.mkQ ((b k + 1 : Nat) : Int) (mh + r + N) hden)
                       (RatQ.mkQ ((c k + 1 : Nat) : Int) (countSumNat c + N) (Nat.add_pos_right _ hN)) := by
    show ((b k + 1 : Nat) : Int) * ((countSumNat c + N : Nat) : Int) ≤
         ((c k + 1 : Nat) : Int) * ((mh + r + N : Nat) : Int)
    have h1 : b k + 1 ≤ c k + 1 := Nat.add_le_add_right (hbk k) 1
    have h2 : countSumNat c + N ≤ mh + r + N := Nat.add_le_add_right hm N
    exact Int.ofNat_le.mpr (Nat.mul_le_mul h1 h2)
  have hmul := RatQ.mul_le_mul_of_nonneg_left hfrac h1me
  have hfl0 : RatQ.le RatQ.zero (RatQ.mul eps (RatQ.mkQ 1 N hN)) :=
    RatQ.mul_nonneg heps0 (by show (0 : Int) * (N : Int) ≤ 1 * 1; rw [Int.zero_mul, Int.mul_one]; decide)
  exact RatQ.le_trans hmul
    (scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero _)) (RatQ.add_le_add (RatQ.le_refl _) hfl0))

/-- Theorem 11(a) Strict Positive Factor Floor: for every grid index `j` and `X ≥ 0`,
    `1 + λ_j (X - m_0) ≥ 1 - ρ > 0`. -/
theorem thm11a_grid_factor_pos_floor {L m0 x : RatQ}
    (hL : RatQ.lt RatQ.zero L) (hm0 : RatQ.lt RatQ.zero m0) (hx : RatQ.le RatQ.zero x) (j : Nat) :
    RatQ.lt RatQ.zero (RatQ.sub RatQ.one (gridRho L hL)) ∧
    RatQ.le (RatQ.sub RatQ.one (gridRho L hL)) (betFactor (gridLam L m0 hL hm0 j) x m0) := by
  have hrho := thm11_gridRho_in_unit_open hL
  refine ⟨scSub_pos_of_lt hrho.2, ?_⟩
  have hpowLe : RatQ.le (scPow (gridRho L hL) (j + 1)) (gridRho L hL) :=
    scLe_of_eqv_right
      (RatQ.mul_le_mul_of_nonneg_left (scPow_le_one (RatQ.le_of_lt hrho.1) (RatQ.le_of_lt hrho.2) j)
        (RatQ.le_of_lt hrho.1))
      (scMul_one _)
  have hlamM0 : RatQ.le (RatQ.mul (gridLam L m0 hL hm0 j) m0) (gridRho L hL) :=
    scLe_of_eqv_left (scDivPos_mul_cancel (scPow (gridRho L hL) (j + 1)) m0 hm0) hpowLe
  have h1m : RatQ.le (RatQ.sub RatQ.one (gridRho L hL))
                     (RatQ.sub RatQ.one (RatQ.mul (gridLam L m0 hL hm0 j) m0)) :=
    RatQ.add_le_add (RatQ.le_refl RatQ.one) (RatQ.neg_le_neg hlamM0)
  have hlamPos := (thm11_gridLam_strictly_admissible hL hm0 j).1
  have hlamX : RatQ.le RatQ.zero (RatQ.mul (gridLam L m0 hL hm0 j) x) :=
    RatQ.mul_nonneg (RatQ.le_of_lt hlamPos) hx
  have hadd := RatQ.add_le_add h1m hlamX
  have hr : RatQ.eqv (RatQ.add (RatQ.sub RatQ.one (RatQ.mul (gridLam L m0 hL hm0 j) m0))
                               (RatQ.mul (gridLam L m0 hL hm0 j) x))
                     (betFactor (gridLam L m0 hL hm0 j) x m0) :=
    RatQ.eqv_trans (scAdd_assoc RatQ.one (RatQ.neg _) _)
      (RatQ.eqv_trans (scEqv_add_congr (RatQ.eqv_refl RatQ.one) (RatQ.add_comm_eqv _ _))
        (scEqv_add_congr (RatQ.eqv_refl RatQ.one) (RatQ.eqv_symm (scMul_sub _ x m0))))
  exact scLe_of_eqv_right (scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero _)) hadd) hr

/-- Pillar 13 `RatInterval` Price Width & Enclosure Bridge (Thm. 7 Eq. 4):
    The Eq. (4) price interval `[L_bar, L_bar + log(1/m_0)]` has nonnegative width `≈ log(1/m_0)`,
    contains both endpoints, and any `widenPad` strictly contains it. -/
theorem thm7_price_interval_width_and_pad (lBar logInvM0 pad : RatQ)
    (hM0 : RatQ.le RatQ.zero logInvM0) (hpad : RatQ.le RatQ.zero pad) :
    let iv := thm7PriceQInterval lBar logInvM0 hM0
    RatQ.le RatQ.zero (RatInterval.width iv) ∧
    RatQ.eqv (RatInterval.width iv) logInvM0 ∧
    RatInterval.contains iv lBar ∧
    RatInterval.contains iv (RatQ.add lBar logInvM0) ∧
    RatInterval.subset iv (RatInterval.widenPad iv pad hpad) := by
  intro iv
  refine ⟨RatInterval.width_nonneg iv, ?_, RatInterval.contains_lo iv, RatInterval.contains_hi iv,
          RatInterval.widenPad_subset iv pad hpad⟩
  show RatQ.eqv (RatQ.sub (RatQ.add lBar logInvM0) lBar) logInvM0
  exact RatQ.eqv_trans (scEqv_sub_congr (RatQ.add_comm_eqv lBar logInvM0) (RatQ.eqv_refl lBar))
    (scAdd_sub_cancel logInvM0 lBar)

end SkillCert.Proofs.ResubmissionPrice
