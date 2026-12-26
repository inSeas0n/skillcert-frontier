/-
  SkillCert.Proofs.ResubmissionPrice — Pillar 4 Proofs: Constructive Rational Log/KL/Entropy
  Intervals (`ConstellationCore.RatInterval` + `Protocol`), Satisfiable Abstract Real-Carrier
  `OrderedRealCarrier V` / `LogLaw V C` (inhabited by `(ℝ, Real.log)`), Gibbs' Inequality,
  Theorem 7 Price of Resubmission-Proofness, Oresme Harmonic Divergence (`H_{2^m} ≥ 1 + m/2`),
  Proposition 9 Minimax Uniform & Harmonic Schedules + Redundancy-Capacity, Theorem 10 Learned
  Laplace-Smoothed Schedule (`(a)`–`(b)`), and Theorem 11 Level-Tuned Geometric Grid & Mixture
  Supermartingale Preservation.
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

/-! ### Private Helpers for `OrderedRealCarrier V` & `sumFinV` -/

private theorem orc_zero_add {V : Type} (C : OrderedRealCarrier V) (x : V) :
    C.add C.zero x = x := by
  rw [C.add_comm, C.add_zero]

private theorem orc_one_mul {V : Type} (C : OrderedRealCarrier V) (x : V) :
    C.mul C.one x = x := by
  rw [C.mul_comm, C.mul_one]

private theorem orc_add_mul {V : Type} (C : OrderedRealCarrier V) (a b c : V) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.mul_add, C.mul_comm c a, C.mul_comm c b]

private theorem orc_mul_zero {V : Type} (C : OrderedRealCarrier V) (x : V) :
    C.mul x C.zero = C.zero := by
  have h1 : C.mul x C.zero = C.add (C.mul x C.zero) (C.mul x C.zero) := by
    conv => lhs; rw [← C.add_zero C.zero]
    exact C.mul_add x C.zero C.zero
  have h2 : C.add (C.mul x C.zero) (C.neg (C.mul x C.zero)) =
            C.add (C.add (C.mul x C.zero) (C.mul x C.zero)) (C.neg (C.mul x C.zero)) :=
    congrArg (fun t => C.add t (C.neg (C.mul x C.zero))) h1
  rw [C.add_neg_cancel, C.add_assoc, C.add_neg_cancel, C.add_zero] at h2
  exact h2.symm

private theorem orc_mul_neg {V : Type} (C : OrderedRealCarrier V) (x y : V) :
    C.mul x (C.neg y) = C.neg (C.mul x y) := by
  have hsum : C.add (C.mul x y) (C.mul x (C.neg y)) = C.zero := by
    rw [← C.mul_add, C.add_neg_cancel, orc_mul_zero]
  have h2 := congrArg (fun t => C.add (C.neg (C.mul x y)) t) hsum
  rw [C.add_zero, ← C.add_assoc, C.add_comm (C.neg (C.mul x y)), C.add_neg_cancel, orc_zero_add] at h2
  exact h2

private theorem orc_mul_sub {V : Type} (C : OrderedRealCarrier V) (x y z : V) :
    C.mul x (C.sub y z) = C.sub (C.mul x y) (C.mul x z) := by
  unfold OrderedRealCarrier.sub
  rw [C.mul_add, orc_mul_neg]

private theorem orc_add_sub_cancel {V : Type} (C : OrderedRealCarrier V) (a b : V) :
    C.sub (C.add a b) b = a := by
  unfold OrderedRealCarrier.sub
  rw [C.add_assoc, C.add_neg_cancel, C.add_zero]

private theorem orc_le_sub_of_add_le {V : Type} (C : OrderedRealCarrier V) {a b c : V}
    (h : C.le (C.add a b) c) : C.le a (C.sub c b) := by
  have h1 := C.add_le_add h (C.le_refl (C.neg b))
  have hL : C.add (C.add a b) (C.neg b) = a := orc_add_sub_cancel C a b
  rw [hL] at h1
  exact h1

private theorem orc_ofRatQ_nonneg {V : Type} (C : OrderedRealCarrier V) {p : RatQ}
    (hp : RatQ.le RatQ.zero p) : C.le C.zero (C.ofRatQ p) := by
  rw [← C.ofRatQ_zero]
  exact C.ofRatQ_le hp

private theorem sumFinV_congr {V : Type} (C : OrderedRealCarrier V) {n : Nat}
    {f g : Fin n → V} (h : ∀ i, f i = g i) : sumFinV C f = sumFinV C g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show C.add (sumFinV C _) (f _) = C.add (sumFinV C _) (g _)
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumFinV_le_sum {V : Type} (C : OrderedRealCarrier V) {n : Nat}
    {f g : Fin n → V} (h : ∀ i, C.le (f i) (g i)) : C.le (sumFinV C f) (sumFinV C g) := by
  induction n with
  | zero => exact C.le_refl C.zero
  | succ k ih =>
    exact C.add_le_add
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨k, Nat.lt_succ_self k⟩)

private theorem sumFinV_nonneg {V : Type} (C : OrderedRealCarrier V) {n : Nat}
    {f : Fin n → V} (h : ∀ i, C.le C.zero (f i)) : C.le C.zero (sumFinV C f) := by
  induction n with
  | zero => exact C.le_refl C.zero
  | succ k ih =>
    have h1 := C.add_le_add
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨k, Nat.lt_succ_self k⟩)
    rw [C.add_zero] at h1
    exact h1

private theorem sumFinV_add {V : Type} (C : OrderedRealCarrier V) {n : Nat} (f g : Fin n → V) :
    sumFinV C (fun i => C.add (f i) (g i)) = C.add (sumFinV C f) (sumFinV C g) := by
  induction n with
  | zero => exact (C.add_zero C.zero).symm
  | succ k ih =>
    show C.add (sumFinV C (fun i : Fin k => C.add (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                                 (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
               (C.add (f ⟨k, Nat.lt_succ_self k⟩) (g ⟨k, Nat.lt_succ_self k⟩)) =
         C.add (C.add (sumFinV C (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨k, Nat.lt_succ_self k⟩))
               (C.add (sumFinV C (fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (g ⟨k, Nat.lt_succ_self k⟩))
    rw [ih]
    let a := sumFinV C (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := sumFinV C (fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let c := f ⟨k, Nat.lt_succ_self k⟩
    let d := g ⟨k, Nat.lt_succ_self k⟩
    show C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d)
    rw [C.add_assoc a b (C.add c d), ← C.add_assoc b c d, C.add_comm b c,
        C.add_assoc c b d, ← C.add_assoc a c (C.add b d)]

private theorem orc_neg_add {V : Type} (C : OrderedRealCarrier V) (x y : V) :
    C.add (C.neg x) (C.neg y) = C.neg (C.add x y) := by
  have hsum : C.add (C.add x y) (C.add (C.neg x) (C.neg y)) = C.zero := by
    rw [C.add_assoc x y _, ← C.add_assoc y (C.neg x) (C.neg y), C.add_comm y (C.neg x),
        C.add_assoc (C.neg x) y (C.neg y), C.add_neg_cancel, C.add_zero, C.add_neg_cancel]
  have h2 := congrArg (fun t => C.add (C.neg (C.add x y)) t) hsum
  rw [C.add_zero, ← C.add_assoc, C.add_comm (C.neg (C.add x y)), C.add_neg_cancel, orc_zero_add] at h2
  exact h2

private theorem sumFinV_neg {V : Type} (C : OrderedRealCarrier V) {n : Nat} (g : Fin n → V) :
    sumFinV C (fun i => C.neg (g i)) = C.neg (sumFinV C g) := by
  induction n with
  | zero =>
    show C.zero = C.neg C.zero
    have hz := C.add_neg_cancel C.zero
    rw [orc_zero_add] at hz
    exact hz.symm
  | succ r ihr =>
    show C.add (sumFinV C (fun i : Fin r => C.neg (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
               (C.neg (g ⟨r, Nat.lt_succ_self r⟩)) =
         C.neg (C.add (sumFinV C (fun i : Fin r => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (g ⟨r, Nat.lt_succ_self r⟩))
    rw [ihr, orc_neg_add]

private theorem sumFinV_sub {V : Type} (C : OrderedRealCarrier V) {n : Nat} (f g : Fin n → V) :
    sumFinV C (fun i => C.sub (f i) (g i)) = C.sub (sumFinV C f) (sumFinV C g) := by
  unfold OrderedRealCarrier.sub
  rw [sumFinV_add C f (fun i => C.neg (g i)), sumFinV_neg C g]

private theorem sumFinV_mul_left {V : Type} (C : OrderedRealCarrier V) {n : Nat}
    (c : V) (f : Fin n → V) :
    sumFinV C (fun i => C.mul c (f i)) = C.mul c (sumFinV C f) := by
  induction n with
  | zero => exact (orc_mul_zero C c).symm
  | succ k ih =>
    show C.add (sumFinV C _) (C.mul c _) = C.mul c (C.add (sumFinV C _) _)
    rw [ih, ← C.mul_add]

private theorem sumFinV_mul_right {V : Type} (C : OrderedRealCarrier V) {n : Nat}
    (f : Fin n → V) (c : V) :
    sumFinV C (fun i => C.mul (f i) c) = C.mul (sumFinV C f) c := by
  induction n with
  | zero => rw [C.mul_comm]; exact (orc_mul_zero C c).symm
  | succ k ih =>
    show C.add (sumFinV C _) (C.mul _ c) = C.mul (C.add (sumFinV C _) _) c
    rw [ih, ← orc_add_mul]

private theorem sumFinV_swap {V : Type} (C : OrderedRealCarrier V) {m n : Nat}
    (f : Fin m → Fin n → V) :
    sumFinV C (fun i => sumFinV C (fun j => f i j)) =
    sumFinV C (fun j => sumFinV C (fun i => f i j)) := by
  induction m with
  | zero =>
    show C.zero = sumFinV C (fun _ : Fin n => C.zero)
    clear f
    induction n with
    | zero => rfl
    | succ r ihr =>
      show C.zero = C.add (sumFinV C (fun _ : Fin r => C.zero)) C.zero
      rw [← ihr, C.add_zero]
  | succ k ih =>
    show C.add (sumFinV C (fun i : Fin k => sumFinV C (fun j : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)))
               (sumFinV C (fun j : Fin n => f ⟨k, Nat.lt_succ_self k⟩ j)) =
         sumFinV C (fun j : Fin n => C.add (sumFinV C (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
                                           (f ⟨k, Nat.lt_succ_self k⟩ j))
    rw [ih, ← sumFinV_add]

private theorem sumFinV_ofRatQ {V : Type} (C : OrderedRealCarrier V) {n : Nat} (f : Fin n → RatQ) :
    sumFinV C (fun i => C.ofRatQ (f i)) = C.ofRatQ (sumFinRatQ f) := by
  induction n with
  | zero => exact C.ofRatQ_zero.symm
  | succ k ih =>
    show C.add (sumFinV C _) (C.ofRatQ _) = C.ofRatQ (RatQ.add (sumFinRatQ _) _)
    rw [ih, C.ofRatQ_add]

/-! ### Constructive Rational Log Brackets & Carrier-Free `RatQ` Gibbs Theorems -/

/-- Every tangent-sound `LogLaw V C` lies inside `C.ofRatQ` of `ratLogQInterval u hu` (`[1 - 1/u, u - 1]`). -/
theorem logLaw_in_ratLogQInterval {V : Type} (C : OrderedRealCarrier V) (L : LogLaw V C)
    (u : RatQ) (hu : RatQ.lt RatQ.zero u) :
    C.le (C.ofRatQ (ratLogQInterval u hu).lo) (L.fn u hu) ∧
    C.le (L.fn u hu) (C.ofRatQ (ratLogQInterval u hu).hi) :=
  ⟨L.tangent_lo u hu, L.tangent_hi u hu⟩

/-- Every tangent-sound `LogLaw V C` satisfies `log(1) = 0`. -/
theorem logLaw_one_eqv_zero {V : Type} (C : OrderedRealCarrier V) (L : LogLaw V C) :
    L.fn RatQ.one (by decide) = C.zero := by
  have hlo := L.tangent_lo RatQ.one (by decide)
  have hhi := L.tangent_hi RatQ.one (by decide)
  have hzLo : C.ofRatQ (ratLogLo RatQ.one (by decide)) = C.zero := by
    rw [C.ofRatQ_congr (by decide : RatQ.eqv (ratLogLo RatQ.one (by decide)) RatQ.zero), C.ofRatQ_zero]
  have hzHi : C.ofRatQ (ratLogHi RatQ.one) = C.zero := by
    rw [C.ofRatQ_congr (by decide : RatQ.eqv (ratLogHi RatQ.one) RatQ.zero), C.ofRatQ_zero]
  rw [hzLo] at hlo
  rw [hzHi] at hhi
  exact C.le_antisymm hhi hlo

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

/-- Carrier-free constructive Gibbs lower-tangent nonnegativity (`GibbsKLNonnegSpec`, zero `LogLaw`):
    For any probability `π` (`∑ π_k = 1`) and positive sub-probability `q` (`∑ q_k ≤ 1`),
    `klTangentLo π q ≈ 1 - ∑ q_k ≥ 0`. -/
theorem klTangentLo_gibbs_nonneg {n : Nat} (pi q : Fin n → RatQ) :
    GibbsKLNonnegSpec pi q (klTangentLo pi q) := by
  intro ⟨_, hpiSum, _, hqSum⟩
  have h1 : RatQ.le RatQ.zero (RatQ.sub RatQ.one (sumFinRatQ q)) :=
    (scSub_nonneg_iff (sumFinRatQ q) RatQ.one).mpr hqSum
  have h2 : RatQ.eqv (klTangentLo pi q) (RatQ.sub RatQ.one (sumFinRatQ q)) :=
    RatQ.eqv_trans (klTangentLo_eqv_sub pi q) (scEqv_sub_congr hpiSum (RatQ.eqv_refl _))
  exact scLe_of_eqv_right h1 (RatQ.eqv_symm h2)

/-- Exact rational bridge to `ConstellationCore.Protocol.chiSqFin`:
    for probability distributions `∑ π = ∑ q = 1`, `klTangentHi π q ≈ chiSqFin π q ≥ 0`. -/
theorem klTangentHi_eqv_chiSq {n : Nat} (pi q : Fin n → RatQ)
    (hq : ∀ i, RatQ.lt RatQ.zero (q i))
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one)
    (hqSum : RatQ.eqv (sumFinRatQ q) RatQ.one) :
    RatQ.eqv (klTangentHi pi q hq) (chiSqFin pi q hq) := by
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

/-- Constructive `QInterval` enclosing `KL(π || q)` (`[klTangentLo, klTangentHi]`, zero `LogLaw`). -/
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

/-- Zero-axiom (`[]`) `RatQ`-only constructive witness that `klTangentLo ≥ 0` on `π = (1/2, 1/2)`,
    `q = (3/4, 1/4)` (`klTangentLo = 0`) and `qSub = (1/2, 1/4)` (`klTangentLo = 1/4 > 0`). -/
theorem kl_tangent_lo_zero_axiom_witness :
    let pi   : Fin 2 → RatQ := fun _ => scMkQ 1 2
    let qEq  : Fin 2 → RatQ := fun i => if i.val = 0 then scMkQ 3 4 else scMkQ 1 4
    let qSub : Fin 2 → RatQ := fun i => if i.val = 0 then scMkQ 1 2 else scMkQ 1 4
    RatQ.bleRat RatQ.zero (klTangentLo pi qEq) = true ∧
    RatQ.beqRat (klTangentLo pi qEq) RatQ.zero = true ∧
    RatQ.bleRat RatQ.zero (klTangentLo pi qSub) = true ∧
    RatQ.beqRat (klTangentLo pi qSub) (scMkQ 1 4) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Carrier-free constructive `RatQ` witness for `klTangentLo ≥ 0` and `klTangentHi ≈ chiSqFin`
    on `π = (1/2, 1/2)`, `q = (3/4, 1/4)` (`klTangentLo = 0`, `klTangentHi = chiSqFin = 1/3`). -/
theorem kl_tangent_ratq_constructive_witness :
    let pi : Fin 2 → RatQ := fun i => if i.val = 0 then scMkQ 1 2 else scMkQ 1 2
    let q  : Fin 2 → RatQ := fun i => if i.val = 0 then scMkQ 3 4 else scMkQ 1 4
    have hq  : ∀ i : Fin 2, RatQ.lt RatQ.zero (q i) := fun i =>
      match i with
      | ⟨0, _⟩ => (by decide : RatQ.lt RatQ.zero (scMkQ 3 4))
      | ⟨_ + 1, _⟩ => (by decide : RatQ.lt RatQ.zero (scMkQ 1 4))
    RatQ.eqv (klTangentLo pi q) RatQ.zero ∧
    RatQ.eqv (klTangentHi pi q hq) (scMkQ 1 3) ∧
    RatQ.eqv (chiSqFin pi q hq) (scMkQ 1 3) ∧
    RatQ.le RatQ.zero (klTangentLo pi q) ∧
    RatQ.le (klTangentLo pi q) (klTangentHi pi q hq) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Constructive tangent sandwich for `KL(π || q)` in any `OrderedRealCarrier V` + `LogLaw V C`:
    `C.ofRatQ (klTangentLo π q) ≤ klLog C L π q ≤ C.ofRatQ (klTangentHi π q)`. -/
theorem klLog_in_tangent_bracket {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C)
    (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    C.le (C.ofRatQ (klTangentLo pi q)) (klLog C L pi q hpi hq) ∧
    C.le (klLog C L pi q hpi hq) (C.ofRatQ (klTangentHi pi q hq)) := by
  refine ⟨?_, ?_⟩
  · unfold klTangentLo klLog
    rw [← sumFinV_ofRatQ C (fun i => RatQ.sub (pi i) (q i))]
    apply sumFinV_le_sum C
    intro i
    have hlo := L.tangent_lo (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i))
    have hmul := C.mul_le_mul_of_nonneg_left hlo (orc_ofRatQ_nonneg C (RatQ.le_of_lt (hpi i)))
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
    have hEqV : C.mul (C.ofRatQ (pi i)) (C.ofRatQ (ratLogLo (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i)))) =
                C.ofRatQ (RatQ.sub (pi i) (q i)) := by
      rw [← C.ofRatQ_mul]
      exact C.ofRatQ_congr hEq
    rw [hEqV] at hmul
    exact hmul
  · unfold klTangentHi klLog
    rw [← sumFinV_ofRatQ C (fun i => RatQ.mul (pi i) (RatQ.sub (RatQ.divPos (pi i) (q i) (hq i)) RatQ.one))]
    apply sumFinV_le_sum C
    intro i
    have hhi := L.tangent_hi (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i))
    have hmul := C.mul_le_mul_of_nonneg_left hhi (orc_ofRatQ_nonneg C (RatQ.le_of_lt (hpi i)))
    rw [← C.ofRatQ_mul] at hmul
    exact hmul

/-- Constructive Gibbs' Inequality in any `OrderedRealCarrier V` + `LogLaw V C` (Thm. 7):
    For any probability `π` (`∑ π_k = 1`) and positive sub-probability `q` (`∑ q_k ≤ 1`),
    `KL(π || q) ≥ 1 - ∑ q_k ≥ 0`. -/
theorem gibbs_kl_nonneg {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C)
    (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    (∀ i : Fin n, RatQ.le RatQ.zero (pi i)) ∧
    RatQ.eqv (sumFinRatQ pi) RatQ.one ∧
    (∀ i : Fin n, RatQ.lt RatQ.zero (q i)) ∧
    RatQ.le (sumFinRatQ q) RatQ.one →
    C.le C.zero (klLog C L pi q hpi hq) := by
  intro hspec
  have hlo0 : RatQ.le RatQ.zero (klTangentLo pi q) := klTangentLo_gibbs_nonneg pi q hspec
  exact C.le_trans (orc_ofRatQ_nonneg C hlo0) (klLog_in_tangent_bracket C L pi q hpi hq).1

theorem klLog_mem_klTangentQInterval {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C)
    (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    C.le (C.ofRatQ (klTangentQInterval pi q hpi hq).lo) (klLog C L pi q hpi hq) ∧
    C.le (klLog C L pi q hpi hq) (C.ofRatQ (klTangentQInterval pi q hpi hq).hi) :=
  klLog_in_tangent_bracket C L pi q hpi hq

/-! ### Entropy, Cross-Entropy Decomposition & Theorem 7 Price of Resubmission-Proofness -/

/-- Exact decomposition `H(π, q) = H(π) + KL(π || q)` in any `OrderedRealCarrier V` + `LogLaw V C`. -/
theorem crossEntropy_eqv_entropy_add_kl {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C)
    (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    crossEntropyLog C L pi q hq = C.add (entropyLog C L pi hpi) (klLog C L pi q hpi hq) := by
  have hterm : ∀ i : Fin n,
      C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))) =
      C.add
        (C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos RatQ.one (pi i) (hpi i)) (scDivPos_pos (by decide) (hpi i))))
        (C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i)))) := by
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
    have hlog := Eq.trans
      (L.congr hinvQ (scMul_pos hinvPi hdivPQ) (RatQ.eqv_symm hprod))
      (L.mul_add (RatQ.divPos RatQ.one (pi i) (hpi i)) (RatQ.divPos (pi i) (q i) (hq i)) hinvPi hdivPQ)
    rw [hlog, C.mul_add]
  exact Eq.trans (sumFinV_congr C hterm) (sumFinV_add C _ _)

/-- Shannon entropy is nonnegative for any probability distribution (`π_k ≤ 1 → log(1/π_k) ≥ 0`). -/
theorem entropyLog_nonneg {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C)
    (pi : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i))
    (hpiLe1 : ∀ i, RatQ.le (pi i) RatQ.one) :
    C.le C.zero (entropyLog C L pi hpi) := by
  apply sumFinV_nonneg C
  intro i
  have h1le : RatQ.le RatQ.one (RatQ.divPos RatQ.one (pi i) (hpi i)) := by
    rw [RatQ.le_divPos_iff RatQ.one (pi i) RatQ.one (hpi i)]
    exact scLe_of_eqv_left (scOne_mul (pi i)) (hpiLe1 i)
  have hlog : C.le C.zero (L.fn (RatQ.divPos RatQ.one (pi i) (hpi i)) (scDivPos_pos (by decide) (hpi i))) := by
    rw [← logLaw_one_eqv_zero C L]
    exact L.mono (by decide) _ h1le
  have hmul := C.mul_le_mul_of_nonneg_left hlog (orc_ofRatQ_nonneg C (RatQ.le_of_lt (hpi i)))
  rw [orc_mul_zero] at hmul
  exact hmul

/-- Theorem 7(a) Lower Bound (Price of Resubmission-Proofness, taking Prop. 6 per-attempt bounds as hypotheses):
    Averaging `K_inf · E[τ_k] ≥ (1-β) log(1/(α_bar q_k)) - h(β)` over `π` yields
    `K_inf · C ≥ (1-β)(log(1/α_bar) + H(π) + KL(π || q)) - h(β)` in any `OrderedRealCarrier V` + `LogLaw V C`. -/
theorem thm7a_lower_bound {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C)
    (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i))
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one)
    {alphaBar : RatQ} {beta hBeta kInf : V} {tauK : Fin n → V}
    (hAlphaBar : RatQ.lt RatQ.zero alphaBar)
    (hStep : ∀ i, C.le
      (C.sub (C.mul (C.sub C.one beta)
        (C.add (L.fn (RatQ.divPos RatQ.one alphaBar hAlphaBar) (scDivPos_pos (by decide) hAlphaBar))
               (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))) hBeta)
      (C.mul kInf (tauK i))) :
    let logInvAB := L.fn (RatQ.divPos RatQ.one alphaBar hAlphaBar) (scDivPos_pos (by decide) hAlphaBar)
    let Ccost := sumFinV C (fun i => C.mul (C.ofRatQ (pi i)) (tauK i))
    C.le
      (C.sub (C.mul (C.sub C.one beta)
        (C.add logInvAB (C.add (entropyLog C L pi hpi) (klLog C L pi q hpi hq)))) hBeta)
      (C.mul kInf Ccost) := by
  intro logInvAB Ccost
  have hsum := sumFinV_le_sum C (fun i =>
    C.mul_le_mul_of_nonneg_left (hStep i) (orc_ofRatQ_nonneg C (RatQ.le_of_lt (hpi i))))
  have hpiSumV : sumFinV C (fun i => C.ofRatQ (pi i)) = C.one := by
    rw [sumFinV_ofRatQ C pi, C.ofRatQ_congr hpiSum, C.ofRatQ_one]
  have hR : sumFinV C (fun i => C.mul (C.ofRatQ (pi i)) (C.mul kInf (tauK i))) = C.mul kInf Ccost := by
    have hsw : ∀ i, C.mul (C.ofRatQ (pi i)) (C.mul kInf (tauK i)) = C.mul kInf (C.mul (C.ofRatQ (pi i)) (tauK i)) := by
      intro i; rw [← C.mul_assoc, C.mul_comm (C.ofRatQ (pi i)) kInf, C.mul_assoc]
    rw [sumFinV_congr C hsw, sumFinV_mul_left C kInf]
  let omb := C.sub C.one beta
  have hL :
      sumFinV C (fun i => C.mul (C.ofRatQ (pi i))
        (C.sub (C.mul omb (C.add logInvAB (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))) hBeta)) =
      C.sub (C.mul omb (C.add logInvAB (C.add (entropyLog C L pi hpi) (klLog C L pi q hpi hq)))) hBeta := by
    have hsplit : ∀ i,
        C.mul (C.ofRatQ (pi i)) (C.sub (C.mul omb (C.add logInvAB (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))) hBeta) =
        C.sub (C.mul omb (C.add (C.mul (C.ofRatQ (pi i)) logInvAB)
          (C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))))
          (C.mul (C.ofRatQ (pi i)) hBeta) := by
      intro i
      rw [orc_mul_sub, ← C.mul_assoc, C.mul_comm (C.ofRatQ (pi i)) omb, C.mul_assoc, C.mul_add]
    rw [sumFinV_congr C hsplit, sumFinV_sub C, sumFinV_mul_left C omb, sumFinV_add C,
        sumFinV_mul_right C _ logInvAB, sumFinV_mul_right C _ hBeta, hpiSumV,
        orc_one_mul C logInvAB, orc_one_mul C hBeta]
    have hce : sumFinV C (fun i => C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))) =
               C.add (entropyLog C L pi hpi) (klLog C L pi q hpi hq) :=
      crossEntropy_eqv_entropy_add_kl C L pi q hpi hq
    rw [hce]
  rw [hL, hR] at hsum
  exact hsum

/-- Theorem 7(b) Upper Bound (taking per-attempt upper bounds as hypotheses):
    Averaging `g_P · E[τ_k] ≤ log(1/α) + log(1/q_k) + log(1/m_0)` over `π` yields
    `g_P · C ≤ log(1/α) + H(π) + KL(π || q) + log(1/m_0)` in any `OrderedRealCarrier V` + `LogLaw V C`. -/
theorem thm7b_upper_bound {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C)
    (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i))
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one)
    {alpha m0 : RatQ} {gP : V} {tauK : Fin n → V}
    (hAlpha : RatQ.lt RatQ.zero alpha) (hM0 : RatQ.lt RatQ.zero m0)
    (hStep : ∀ i, C.le (C.mul gP (tauK i))
      (C.add (C.add (L.fn (RatQ.divPos RatQ.one alpha hAlpha) (scDivPos_pos (by decide) hAlpha))
                    (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))
             (L.fn (RatQ.divPos RatQ.one m0 hM0) (scDivPos_pos (by decide) hM0)))) :
    let logInvA := L.fn (RatQ.divPos RatQ.one alpha hAlpha) (scDivPos_pos (by decide) hAlpha)
    let logInvM0 := L.fn (RatQ.divPos RatQ.one m0 hM0) (scDivPos_pos (by decide) hM0)
    let Ccost := sumFinV C (fun i => C.mul (C.ofRatQ (pi i)) (tauK i))
    C.le (C.mul gP Ccost)
      (C.add (C.add logInvA (C.add (entropyLog C L pi hpi) (klLog C L pi q hpi hq))) logInvM0) := by
  intro logInvA logInvM0 Ccost
  have hsum := sumFinV_le_sum C (fun i =>
    C.mul_le_mul_of_nonneg_left (hStep i) (orc_ofRatQ_nonneg C (RatQ.le_of_lt (hpi i))))
  have hpiSumV : sumFinV C (fun i => C.ofRatQ (pi i)) = C.one := by
    rw [sumFinV_ofRatQ C pi, C.ofRatQ_congr hpiSum, C.ofRatQ_one]
  have hL : sumFinV C (fun i => C.mul (C.ofRatQ (pi i)) (C.mul gP (tauK i))) = C.mul gP Ccost := by
    have hsw : ∀ i, C.mul (C.ofRatQ (pi i)) (C.mul gP (tauK i)) = C.mul gP (C.mul (C.ofRatQ (pi i)) (tauK i)) := by
      intro i; rw [← C.mul_assoc, C.mul_comm (C.ofRatQ (pi i)) gP, C.mul_assoc]
    rw [sumFinV_congr C hsw, sumFinV_mul_left C gP]
  have hR :
      sumFinV C (fun i => C.mul (C.ofRatQ (pi i)) (C.add (C.add logInvA (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))) logInvM0)) =
      C.add (C.add logInvA (C.add (entropyLog C L pi hpi) (klLog C L pi q hpi hq))) logInvM0 := by
    have hsp : ∀ i,
        C.mul (C.ofRatQ (pi i)) (C.add (C.add logInvA (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))) logInvM0) =
        C.add (C.add (C.mul (C.ofRatQ (pi i)) logInvA)
          (C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))))
          (C.mul (C.ofRatQ (pi i)) logInvM0) := by
      intro i; rw [C.mul_add, C.mul_add]
    rw [sumFinV_congr C hsp, sumFinV_add C, sumFinV_add C,
        sumFinV_mul_right C _ logInvA, sumFinV_mul_right C _ logInvM0, hpiSumV,
        orc_one_mul C logInvA, orc_one_mul C logInvM0]
    have hce : sumFinV C (fun i => C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i)))) =
               C.add (entropyLog C L pi hpi) (klLog C L pi q hpi hq) :=
      crossEntropy_eqv_entropy_add_kl C L pi q hpi hq
    rw [hce]
  rw [hL, hR] at hsum
  exact hsum

/-- Theorem 7 Eq. (4) Real-Carrier Interval Sandwich (Power-One Kelly Bet):
    `L_bar ≤ K_inf · C ≤ L_bar + log(1/m_0)` with overshoot width `log(1/m_0)` independent of `π` and `q`. -/
theorem thm7_eq4_interval_sandwich {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C)
    (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i))
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one)
    {alpha m0 : RatQ} {kInf : V} {tauK : Fin n → V}
    (hAlpha : RatQ.lt RatQ.zero alpha)
    (hM0Pos : RatQ.lt RatQ.zero m0) (hM0Le1 : RatQ.le m0 RatQ.one)
    (hLo : ∀ i, C.le
      (C.add (L.fn (RatQ.divPos RatQ.one alpha hAlpha) (scDivPos_pos (by decide) hAlpha))
             (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))
      (C.mul kInf (tauK i)))
    (hHi : ∀ i, C.le (C.mul kInf (tauK i))
      (C.add (C.add (L.fn (RatQ.divPos RatQ.one alpha hAlpha) (scDivPos_pos (by decide) hAlpha))
                    (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))
             (L.fn (RatQ.divPos RatQ.one m0 hM0Pos) (scDivPos_pos (by decide) hM0Pos)))) :
    let logInvA := L.fn (RatQ.divPos RatQ.one alpha hAlpha) (scDivPos_pos (by decide) hAlpha)
    let logInvM0 := L.fn (RatQ.divPos RatQ.one m0 hM0Pos) (scDivPos_pos (by decide) hM0Pos)
    let lBar := C.add logInvA (C.add (entropyLog C L pi hpi) (klLog C L pi q hpi hq))
    let Ccost := sumFinV C (fun i => C.mul (C.ofRatQ (pi i)) (tauK i))
    C.le C.zero logInvM0 ∧ C.le lBar (C.mul kInf Ccost) ∧ C.le (C.mul kInf Ccost) (C.add lBar logInvM0) := by
  intro logInvA logInvM0 lBar Ccost
  have hM0Nonneg : C.le C.zero logInvM0 := by
    have h1le : RatQ.le RatQ.one (RatQ.divPos RatQ.one m0 hM0Pos) := by
      rw [RatQ.le_divPos_iff RatQ.one m0 RatQ.one hM0Pos]
      exact scLe_of_eqv_left (scOne_mul m0) hM0Le1
    rw [← logLaw_one_eqv_zero C L]
    exact L.mono (by decide) _ h1le
  have hNegZero : C.neg C.zero = C.zero := by
    have hz := C.add_neg_cancel C.zero
    rw [orc_zero_add] at hz
    exact hz
  have hSubZero : ∀ x : V, C.sub x C.zero = x := by
    intro x; unfold OrderedRealCarrier.sub; rw [hNegZero, C.add_zero]
  refine ⟨hM0Nonneg, ?_, thm7b_upper_bound C L pi q hpi hq hpiSum hAlpha hM0Pos hHi⟩
  have hStep0 : ∀ i, C.le
      (C.sub (C.mul (C.sub C.one C.zero)
        (C.add logInvA (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))) C.zero)
      (C.mul kInf (tauK i)) := by
    intro i; rw [hSubZero, hSubZero, orc_one_mul]; exact hLo i
  have h7a := thm7a_lower_bound C L pi q hpi hq hpiSum hAlpha hStep0
  dsimp only at h7a
  rw [hSubZero, hSubZero, orc_one_mul] at h7a
  exact h7a

/-- Carrier-free constructive Tier-1 `ResubmissionPriceSpec` enclosure on exact `QInterval`. -/
theorem thm7_rat_price_enclosure (lBar logInvM0 kInfCost : RatQ)
    (hM0 : RatQ.le RatQ.zero logInvM0)
    (hLo : RatQ.le lBar kInfCost)
    (hHi : RatQ.le kInfCost (RatQ.add lBar logInvM0)) :
    ResubmissionPriceSpec kInfCost (thm7PriceQInterval lBar logInvM0 hM0) :=
  ⟨hLo, hHi⟩

/-! ### Proposition 9(d) Pigeonhole Weight Bound & Oresme Harmonic Divergence -/

/-- Proposition 9(d) Pigeonhole Minimum Weight: for any sub-probability `q` on `Fin N` (`N > 0`, `∑ q ≤ 1`),
    there exists some attempt `k` with `q_k ≤ 1/N` (implying worst-case attempt penalty ≥ `log N`). -/
theorem prop9d_exists_weight_le_inv_n {N : Nat} (hN : 0 < N) (q : Fin N → RatQ)
    (hqSum : RatQ.le (sumFinRatQ q) RatQ.one) :
    ∃ k : Fin N, RatQ.le (q k) (RatQ.mkQ 1 N hN) := by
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

/-- Harmonic block lower bound helper: `∑_{i=1}^j 1/(k+i) ≥ j/(k+j)`. -/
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

/-- Oresme harmonic divergence lower bound `H_{2^m} ≥ 1 + m / 2`, constructively ruling out
    infinite `1/k`-tail schedules (note: full Corollary 8 `∑ 1/(k log k)` / Elias–Rissanen
    universal schedule is outside the finite-rational scope). -/
theorem harmonic_dyadic_divergence (m : Nat) :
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

theorem prop9_uniform_kl_le_logN {V : Type} {N : Nat} (hN : 0 < N)
    (C : OrderedRealCarrier V) (L : LogLaw V C) (pi : Fin N → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i))
    (hpiLe1 : ∀ i, RatQ.le (pi i) RatQ.one)
    (hpiSum : RatQ.eqv (sumFinRatQ pi) RatQ.one) :
    have hNPos : RatQ.lt RatQ.zero (RatQ.ofNat N) := by
      show (0 : Int) * 1 < (N : Int) * 1; rw [Int.zero_mul, Int.mul_one]; exact Int.natCast_pos.mpr hN
    have huPos : ∀ i : Fin N, RatQ.lt RatQ.zero (uniformSched N hN i) := by
      intro _; show (0 : Int) * (N : Int) < 1 * 1; rw [Int.zero_mul, Int.mul_one]; decide
    C.le (klLog C L pi (uniformSched N hN) hpi huPos) (L.fn (RatQ.ofNat N) hNPos) := by
  intro hNPos huPos
  have hinvU : ∀ i : Fin N, RatQ.eqv (RatQ.divPos RatQ.one (uniformSched N hN i) (huPos i)) (RatQ.ofNat N) := by
    intro i
    show (1 * (N : Int)) * ((1 : Nat) : Int) = (N : Int) * ((1 * (1 : Int).toNat : Nat) : Int)
    have h11 : ((1 * (1 : Int).toNat : Nat) : Int) = 1 := rfl
    rw [Int.one_mul, Int.natCast_one, Int.mul_one, h11, Int.mul_one]
  have hpiSumV : sumFinV C (fun i => C.ofRatQ (pi i)) = C.one := by
    rw [sumFinV_ofRatQ C pi, C.ofRatQ_congr hpiSum, C.ofRatQ_one]
  have hce : crossEntropyLog C L pi (uniformSched N hN) huPos = L.fn (RatQ.ofNat N) hNPos := by
    unfold crossEntropyLog
    have h1 : ∀ i : Fin N,
        C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos RatQ.one (uniformSched N hN i) (huPos i)) (scDivPos_pos (by decide) (huPos i))) =
        C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.ofNat N) hNPos) := fun i =>
      congrArg (C.mul (C.ofRatQ (pi i))) (L.congr (scDivPos_pos (by decide) (huPos i)) hNPos (hinvU i))
    rw [sumFinV_congr C h1, sumFinV_mul_right C _ (L.fn (RatQ.ofNat N) hNPos), hpiSumV, orc_one_mul]
  have hdec := crossEntropy_eqv_entropy_add_kl C L pi (uniformSched N hN) hpi huPos
  have hent := entropyLog_nonneg C L pi hpi hpiLe1
  have hle := C.add_le_add hent (C.le_refl (klLog C L pi (uniformSched N hN) hpi huPos))
  rw [orc_zero_add, ← hdec, hce] at hle
  exact hle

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
  exact RatQ.eqv_trans (scSumFinRatQ_congr hfac)
    (RatQ.eqv_trans (scSumFinRatQ_mul_right (fun k : Fin N => scInvNatSucc k.val) (RatQ.divPos RatQ.one (scHarmonic N) hHN))
      (RatQ.eqv_trans (scEqv_mul_congr (sumFinRatQ_invNatSucc_eqv_harmonic N) (RatQ.eqv_refl _))
        (scMul_divPos_cancel RatQ.one (scHarmonic N) hHN)))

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

/-- Proposition 9(c) Redundancy-Capacity Easy Half in `OrderedRealCarrier V` + `LogLaw V C`:
    For any mixture `π̄_w = ∑_j w_j π_j` and any positive schedule `q`,
    `∑_j w_j KL(π_j || q) = ∑_j w_j KL(π_j || π̄_w) + KL(π̄_w || q) ≥ ∑_j w_j KL(π_j || π̄_w)`. -/
theorem prop9c_redundancy_capacity_lower {V : Type} {M N : Nat}
    (C : OrderedRealCarrier V) (L : LogLaw V C)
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
      cases M with
      | zero =>
        have h01 : (0 : Int) = 1 := hwSum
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
    C.le
      (sumFinV C (fun j => C.mul (C.ofRatQ (w j)) (klLog C L (pis j) piBar (hpiPos j) hBarPos)))
      (sumFinV C (fun j => C.mul (C.ofRatQ (w j)) (klLog C L (pis j) q (hpiPos j) hqPos))) := by
  intro piBar hBarPos
  have hlogSplit : ∀ (j : Fin M) (i : Fin N),
      L.fn (RatQ.divPos (pis j i) (q i) (hqPos i)) (scDivPos_pos (hpiPos j i) (hqPos i)) =
      C.add
        (L.fn (RatQ.divPos (pis j i) (piBar i) (hBarPos i)) (scDivPos_pos (hpiPos j i) (hBarPos i)))
        (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i))) := by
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
    exact Eq.trans (L.congr _ _ (RatQ.eqv_symm hprod)) (L.mul_add _ _ _ _)
  have hKLj : ∀ j : Fin M,
      klLog C L (pis j) q (hpiPos j) hqPos =
      C.add (klLog C L (pis j) piBar (hpiPos j) hBarPos)
            (sumFinV C (fun i => C.mul (C.ofRatQ (pis j i))
              (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i))))) := by
    intro j
    unfold klLog
    have hterm : ∀ i : Fin N,
        C.mul (C.ofRatQ (pis j i)) (L.fn (RatQ.divPos (pis j i) (q i) (hqPos i)) (scDivPos_pos (hpiPos j i) (hqPos i))) =
        C.add
          (C.mul (C.ofRatQ (pis j i)) (L.fn (RatQ.divPos (pis j i) (piBar i) (hBarPos i)) (scDivPos_pos (hpiPos j i) (hBarPos i))))
          (C.mul (C.ofRatQ (pis j i)) (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i)))) := by
      intro i; rw [hlogSplit j i, C.mul_add]
    rw [sumFinV_congr C hterm, sumFinV_add C]
  have htot :
      sumFinV C (fun j => C.mul (C.ofRatQ (w j)) (klLog C L (pis j) q (hpiPos j) hqPos)) =
      C.add
        (sumFinV C (fun j => C.mul (C.ofRatQ (w j)) (klLog C L (pis j) piBar (hpiPos j) hBarPos)))
        (klLog C L piBar q hBarPos hqPos) := by
    have h1 :
        sumFinV C (fun j => C.mul (C.ofRatQ (w j)) (klLog C L (pis j) q (hpiPos j) hqPos)) =
        C.add
          (sumFinV C (fun j => C.mul (C.ofRatQ (w j)) (klLog C L (pis j) piBar (hpiPos j) hBarPos)))
          (sumFinV C (fun j => C.mul (C.ofRatQ (w j)) (sumFinV C (fun i => C.mul (C.ofRatQ (pis j i))
            (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i))))))) := by
      have hm : ∀ j : Fin M,
          C.mul (C.ofRatQ (w j)) (klLog C L (pis j) q (hpiPos j) hqPos) =
          C.add (C.mul (C.ofRatQ (w j)) (klLog C L (pis j) piBar (hpiPos j) hBarPos))
                (C.mul (C.ofRatQ (w j)) (sumFinV C (fun i => C.mul (C.ofRatQ (pis j i))
                  (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i)))))) := by
        intro j; rw [hKLj j, C.mul_add]
      rw [sumFinV_congr C hm, sumFinV_add C]
    have h2 :
        sumFinV C (fun j => C.mul (C.ofRatQ (w j)) (sumFinV C (fun i => C.mul (C.ofRatQ (pis j i))
          (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i)))))) =
        klLog C L piBar q hBarPos hqPos := by
      have hpush : ∀ j : Fin M,
          C.mul (C.ofRatQ (w j)) (sumFinV C (fun i => C.mul (C.ofRatQ (pis j i))
            (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i))))) =
          sumFinV C (fun i => C.mul (C.ofRatQ (RatQ.mul (w j) (pis j i)))
            (L.fn (RatQ.divPos (piBar i) (q i) (hqPos i)) (scDivPos_pos (hBarPos i) (hqPos i)))) := by
        intro j
        rw [← sumFinV_mul_left C (C.ofRatQ (w j))]
        apply sumFinV_congr C
        intro i; rw [← C.mul_assoc, ← C.ofRatQ_mul]
      rw [sumFinV_congr C hpush, sumFinV_swap C]
      apply sumFinV_congr C
      intro i
      rw [sumFinV_mul_right C, sumFinV_ofRatQ C]
    rw [h1, h2]
  have hBarSum : RatQ.eqv (sumFinRatQ piBar) RatQ.one :=
    RatQ.eqv_trans (RatQ.eqv_symm (scSumFinRatQ_swap (fun j i => RatQ.mul (w j) (pis j i))))
      (RatQ.eqv_trans
        (scSumFinRatQ_congr (fun j => RatQ.eqv_trans (scSumFinRatQ_mul_left (w j) (pis j))
          (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl (w j)) (hpiSum j)) (scMul_one (w j)))))
        hwSum)
  have hklNN : C.le C.zero (klLog C L piBar q hBarPos hqPos) :=
    gibbs_kl_nonneg C L piBar q hBarPos hqPos
      ⟨fun i => RatQ.le_of_lt (hBarPos i), hBarSum, hqPos, hqSum⟩
  have hle := C.add_le_add
    (C.le_refl (sumFinV C (fun j => C.mul (C.ofRatQ (w j)) (klLog C L (pis j) piBar (hpiPos j) hBarPos))))
    hklNN
  rw [C.add_zero, ← htot] at hle
  exact hle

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
    `KL(π || q̂) ≤ log(N / ε) - H(π)` AND `KL(π || q̂) ≤ log(N / ε)` in any `OrderedRealCarrier V` + `LogLaw V C`. -/
theorem thm10b_pathwise_kl_ceiling {V : Type} {N : Nat} (hN : 0 < N)
    (C : OrderedRealCarrier V) (L : LogLaw V C)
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
    C.le (klLog C L pi (learnedSched N hN eps counts) hpi hqPos)
         (C.sub (L.fn (RatQ.divPos (RatQ.ofNat N) eps heps0) hNEpsPos) (entropyLog C L pi hpi)) ∧
    C.le (klLog C L pi (learnedSched N hN eps counts) hpi hqPos)
         (L.fn (RatQ.divPos (RatQ.ofNat N) eps heps0) hNEpsPos) := by
  intro hqPos hNEpsPos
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
  have hpiSumV : sumFinV C (fun i => C.ofRatQ (pi i)) = C.one := by
    rw [sumFinV_ofRatQ C pi, C.ofRatQ_congr hpiSum, C.ofRatQ_one]
  have hceLe : C.le (crossEntropyLog C L pi (learnedSched N hN eps counts) hqPos)
                    (L.fn (RatQ.divPos (RatQ.ofNat N) eps heps0) hNEpsPos) := by
    have hsum := sumFinV_le_sum C (fun k =>
      C.mul_le_mul_of_nonneg_left
        (L.mono (scDivPos_pos (by decide) (hqPos k)) hNEpsPos (hpt k))
        (orc_ofRatQ_nonneg C (RatQ.le_of_lt (hpi k))))
    rw [sumFinV_mul_right C _ (L.fn (RatQ.divPos (RatQ.ofNat N) eps heps0) hNEpsPos), hpiSumV, orc_one_mul] at hsum
    exact hsum
  have hdec := crossEntropy_eqv_entropy_add_kl C L pi (learnedSched N hN eps counts) hpi hqPos
  have hAddLe : C.le (C.add (klLog C L pi (learnedSched N hN eps counts) hpi hqPos) (entropyLog C L pi hpi))
                     (L.fn (RatQ.divPos (RatQ.ofNat N) eps heps0) hNEpsPos) := by
    rw [C.add_comm, ← hdec]
    exact hceLe
  have hSubBound := orc_le_sub_of_add_le C hAddLe
  have hent := entropyLog_nonneg C L pi hpi hpiLe1
  have hle := C.add_le_add hent (C.le_refl (klLog C L pi (learnedSched N hN eps counts) hpi hqPos))
  rw [orc_zero_add, ← hdec] at hle
  exact ⟨hSubBound, C.le_trans hle hceLe⟩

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

/-- Proposition 9(d) Monotone-Class Minimax Excess Bound in `OrderedRealCarrier V` + `LogLaw V C`:
    For EVERY non-increasing distribution `π ∈ Π_N^↓`, the harmonic schedule `q_k = 1 / ((k+1) H_N)`
    satisfies `KL(π || q^{harm}) ≤ log(H_N)`. -/
theorem prop9d_harmonic_nonincreasing_kl_le_logH {V : Type} {N : Nat} (hN : 0 < N)
    (C : OrderedRealCarrier V) (L : LogLaw V C)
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
    C.le (klLog C L pi (harmonicSched N hN) hpi hqPos)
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
    have hpref := scLe_of_eqv_right
      (prefix_nonincreasing_le_sum pi (fun i => RatQ.le_of_lt (hpi i)) hanti k) hpiSum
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
  have hpiSumV : sumFinV C (fun i => C.ofRatQ (pi i)) = C.one := by
    rw [sumFinV_ofRatQ C pi, C.ofRatQ_congr hpiSum, C.ofRatQ_one]
  have hsum := sumFinV_le_sum C (fun k =>
    C.mul_le_mul_of_nonneg_left
      (L.mono (scDivPos_pos (hpi k) (hqPos k)) hHN (hpt k))
      (orc_ofRatQ_nonneg C (RatQ.le_of_lt (hpi k))))
  rw [sumFinV_mul_right C _ (L.fn (scHarmonic N) hHN), hpiSumV, orc_one_mul] at hsum
  exact hsum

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
