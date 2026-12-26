/-
  SkillCert.Core — Exact Rational Algebra, Sum/Product/Power Bridges & RatInterval Helpers
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec

namespace SkillCert.Core

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.RatInterval
open SkillCert.Spec

/-! ### Exact Rational & Interval Constructors -/

/-- Canonical positive-denominator rational constructor via `ConstellationCore.RatQ.mkQ`. -/
def scMkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ :=
  RatQ.mkQ n d hd

/-- Canonical GCD-normalized rational constructor via `ConstellationCore.RatQ.mkNorm`. -/
def scNorm (n : Int) (d : Nat) : RatQ :=
  RatQ.mkNorm n d

/-- Unit probability interval `[0, 1]` as a Pillar 13 `RatInterval.QInterval`. -/
def scUnitBox : QInterval :=
  ⟨RatQ.zero, RatQ.one, by decide⟩

/-- Exact rational power `a^n` for `n : Nat`. -/
def scPow (a : RatQ) : Nat → RatQ
  | 0 => RatQ.one
  | k + 1 => RatQ.mul a (scPow a k)

/-- Exact list sum of `RatQ`. -/
def scSumList : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add x (scSumList xs)

/-- Exact list product of `RatQ`. -/
def scProdList : List RatQ → RatQ
  | [] => RatQ.one
  | x :: xs => RatQ.mul x (scProdList xs)

/-- Exact rational `1 / (k + 1)` for `k : Nat`. -/
def scInvNatSucc (k : Nat) : RatQ :=
  RatQ.mkQ 1 (k + 1) (Nat.zero_lt_succ k)

/-- Exact finite harmonic number `H_N = ∑_{k=1}^N 1/k` (`H_0 = 0`). -/
def scHarmonic : Nat → RatQ
  | 0 => RatQ.zero
  | k + 1 => RatQ.add (scHarmonic k) (scInvNatSucc k)

/-! ### Elementary `Int` & `RatQ` Ring/Order Lemmas (Strictly <= {propext}) -/

theorem scInt_mul_right_comm (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

theorem scInt_add_right_comm (a b c : Int) : a + b + c = a + c + b := by
  rw [Int.add_assoc, Int.add_comm b c, ← Int.add_assoc]

theorem scInt_mul_nonneg_of_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : (0 : Int) ≤ a * b := by
  have ha' : (0 : Int) ≤ -a := by
    have h := Int.neg_le_neg ha
    simpa using h
  have hb' : (0 : Int) ≤ -b := by
    have h := Int.neg_le_neg hb
    simpa using h
  have hprod : (0 : Int) ≤ (-a) * (-b) := RatQ.int_mul_nonneg ha' hb'
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hprod
  exact hprod

theorem scEqv_neg_congr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, h]

theorem scEqv_add_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.add a c) (RatQ.add b d) :=
  RatQ.le_antisymm_eqv
    (RatQ.add_le_add (RatQ.le_of_eqv hab) (RatQ.le_of_eqv hcd))
    (RatQ.add_le_add (RatQ.le_of_eqv (RatQ.eqv_symm hab)) (RatQ.le_of_eqv (RatQ.eqv_symm hcd)))

theorem scEqv_sub_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.sub a c) (RatQ.sub b d) :=
  scEqv_add_congr hab (scEqv_neg_congr hcd)

theorem scEqv_mul_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.mul a c) (RatQ.mul b d) := by
  show (a.num * c.num) * ((b.den * d.den : Nat) : Int) =
       (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  rw [RatQ.int_mul4 a.num c.num (b.den : Int) (d.den : Int),
      RatQ.int_mul4 b.num d.num (a.den : Int) (c.den : Int)]
  rw [hab, hcd]

theorem scLe_of_eqv_left {a b c : RatQ} (hab : RatQ.eqv a b) (hbc : RatQ.le b c) :
    RatQ.le a c :=
  RatQ.le_trans (RatQ.le_of_eqv hab) hbc

theorem scLe_of_eqv_right {a b c : RatQ} (hab : RatQ.le a b) (hbc : RatQ.eqv b c) :
    RatQ.le a c :=
  RatQ.le_trans hab (RatQ.le_of_eqv hbc)

theorem scLt_of_eqv_left {a b c : RatQ} (hab : RatQ.eqv a b) (hbc : RatQ.lt b c) :
    RatQ.lt a c :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv hab) hbc

theorem scLt_of_eqv_right {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.eqv b c) :
    RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (RatQ.le_of_eqv hbc)

theorem scAdd_zero (a : RatQ) : RatQ.eqv (RatQ.add a RatQ.zero) a := by
  show (a.num * ((1 : Nat) : Int) + 0 * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem scZero_add (a : RatQ) : RatQ.eqv (RatQ.add RatQ.zero a) a :=
  RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.zero a) (scAdd_zero a)

theorem scAdd_assoc (a b c : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
       ((a.den * b.den * c.den : Nat) : Int)
  rw [Nat.mul_assoc a.den b.den c.den]
  apply congrArg (fun z => z * ((a.den * (b.den * c.den) : Nat) : Int))
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  rw [Int.mul_assoc a.num (b.den : Int) (c.den : Int)]
  rw [scInt_mul_right_comm b.num (a.den : Int) (c.den : Int)]
  rw [← Int.mul_assoc c.num (a.den : Int) (b.den : Int),
      scInt_mul_right_comm c.num (a.den : Int) (b.den : Int)]
  rw [Int.add_assoc]

theorem scAdd_neg_self (a : RatQ) : RatQ.eqv (RatQ.add a (RatQ.neg a)) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
       0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem scSub_self (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero :=
  scAdd_neg_self a

theorem scNeg_neg (a : RatQ) : RatQ.neg (RatQ.neg a) = a := by
  cases a with
  | mk num den hpos =>
    simp [RatQ.neg]

theorem scNeg_add (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
  show (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
       ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem scMul_one (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.one) a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Nat.mul_one]

theorem scOne_mul (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.one a) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.one a) (scMul_one a)

theorem scMul_zero (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = 0 * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem scZero_mul (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (scMul_zero a)

theorem scMul_assoc (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) := by
  show (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * ((a.den * b.den * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem scNeg_mul (a b : RatQ) : RatQ.eqv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) := by
  show ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem scMul_neg (a b : RatQ) : RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem scMul_add (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
       ((a.den * b.den * (a.den * c.den) : Nat) : Int) =
       (a.num * b.num * ((a.den * c.den : Nat) : Int) +
        a.num * c.num * ((a.den * b.den : Nat) : Int)) *
       ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.mul_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 :
      a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    have hL : a.num * (b.num * (c.den : Int)) = a.num * b.num * (c.den : Int) :=
      (Int.mul_assoc _ _ _).symm
    rw [hL, Int.mul_assoc (a.num * b.num) (c.den : Int),
        Int.mul_assoc (a.num * b.num) ((a.den : Int) * (c.den : Int))]
    apply congrArg (fun z => (a.num * b.num) * z)
    rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int))]
    rw [← Int.mul_assoc (c.den : Int) ((a.den : Int) * (c.den : Int)) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (c.den : Int)) (c.den : Int) ((a.den : Int) * (b.den : Int))]
    apply congrArg (fun z => ((a.den : Int) * (c.den : Int)) * z)
    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int)), Int.mul_assoc]
  have h2 :
      a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    have hL : a.num * (c.num * (b.den : Int)) = a.num * c.num * (b.den : Int) :=
      (Int.mul_assoc _ _ _).symm
    rw [hL, Int.mul_assoc (a.num * c.num) (b.den : Int),
        Int.mul_assoc (a.num * c.num) ((a.den : Int) * (b.den : Int))]
    apply congrArg (fun z => (a.num * c.num) * z)
    rw [← Int.mul_assoc (b.den : Int), Int.mul_comm (b.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (b.den : Int)) (b.den : Int)]
    apply congrArg (fun z => ((a.den : Int) * (b.den : Int)) * z)
    rw [Int.mul_comm (b.den : Int) ((a.den : Int) * (c.den : Int)), Int.mul_assoc,
        Int.mul_comm (c.den : Int) (b.den : Int)]
  rw [h1, h2]

theorem scAdd_mul (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) := by
  exact RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.add a b) c)
    (RatQ.eqv_trans (scMul_add c a b)
      (scEqv_add_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b)))

theorem scMul_sub (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) :=
  RatQ.eqv_trans (scMul_add a b (RatQ.neg c))
    (scEqv_add_congr (RatQ.eqv_refl _) (scMul_neg a c))

theorem scSub_mul (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) :=
  RatQ.eqv_trans (scAdd_mul a (RatQ.neg b) c)
    (scEqv_add_congr (RatQ.eqv_refl _) (scNeg_mul b c))

theorem scAdd_sub_cancel (a b : RatQ) :
    RatQ.eqv (RatQ.sub (RatQ.add a b) b) a :=
  RatQ.eqv_trans (scAdd_assoc a b (RatQ.neg b))
    (RatQ.eqv_trans (scEqv_add_congr (RatQ.eqv_refl a) (scAdd_neg_self b)) (scAdd_zero a))

theorem scSub_add_cancel (a b : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub a b) b) a :=
  RatQ.eqv_trans (scAdd_assoc a (RatQ.neg b) b)
    (RatQ.eqv_trans
      (scEqv_add_congr (RatQ.eqv_refl a)
        (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg b) b) (scAdd_neg_self b)))
      (scAdd_zero a))

theorem scSub_nonneg_iff (a b : RatQ) :
    RatQ.le RatQ.zero (RatQ.sub b a) ↔ RatQ.le a b := by
  constructor
  · intro h
    have h1 := RatQ.add_le_add (RatQ.le_refl a) h
    have hL : RatQ.eqv (RatQ.add a RatQ.zero) a := scAdd_zero a
    have hR : RatQ.eqv (RatQ.add a (RatQ.sub b a)) b :=
      RatQ.eqv_trans (RatQ.add_comm_eqv a (RatQ.sub b a)) (scSub_add_cancel b a)
    exact scLe_of_eqv_right (scLe_of_eqv_left (RatQ.eqv_symm hL) h1) hR
  · intro h
    have h1 := RatQ.add_le_add h (RatQ.le_refl (RatQ.neg a))
    exact scLe_of_eqv_left (RatQ.eqv_symm (scAdd_neg_self a)) h1

theorem scSub_pos_of_lt {a b : RatQ} (h : RatQ.lt a b) :
    RatQ.lt RatQ.zero (RatQ.sub b a) := by
  show (0 : Int) * ((b.den * a.den : Nat) : Int) <
       (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]
  exact Int.sub_pos.mpr h

theorem scMul_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.mul a b) := by
  have han : (0 : Int) < a.num := RatQ.pos_num_of_zero_lt ha
  have hbn : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  show (0 : Int) * ((a.den * b.den : Nat) : Int) < (a.num * b.num) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact RatQ.int_mul_pos han hbn

theorem scMul_lt_mul_of_pos_left {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul c a) (RatQ.mul c b) := by
  have hcn : (0 : Int) < c.num := RatQ.pos_num_of_zero_lt hc
  have hcd : (0 : Int) < (c.den : Int) := RatQ.den_int_pos c
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) <
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  rw [RatQ.int_mul4 c.num a.num (c.den : Int) (b.den : Int),
      RatQ.int_mul4 c.num b.num (c.den : Int) (a.den : Int)]
  have hpos : (0 : Int) < c.num * (c.den : Int) := RatQ.int_mul_pos hcn hcd
  have hsub : (0 : Int) < b.num * (a.den : Int) - a.num * (b.den : Int) :=
    Int.sub_pos.mpr h
  have hprod : (0 : Int) < (c.num * (c.den : Int)) * (b.num * (a.den : Int) - a.num * (b.den : Int)) :=
    RatQ.int_mul_pos hpos hsub
  rw [Int.mul_sub] at hprod
  exact Int.sub_pos.mp hprod

theorem scMul_lt_mul_of_pos_right {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul a c) (RatQ.mul b c) :=
  scLt_of_eqv_right
    (scLt_of_eqv_left (RatQ.mul_comm_eqv a c) (scMul_lt_mul_of_pos_left h hc))
    (RatQ.mul_comm_eqv c b)

theorem scDivPos_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.divPos a b hb) := by
  have han : (0 : Int) < a.num := RatQ.pos_num_of_zero_lt ha
  have hbd : (0 : Int) < (b.den : Int) := RatQ.den_int_pos b
  show (0 : Int) * ((a.den * b.num.toNat : Nat) : Int) < (a.num * (b.den : Int)) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact RatQ.int_mul_pos han hbd

theorem scDivPos_mul_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) a := by
  have hbn : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have hto : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbn)
  show (a.num * (b.den : Int) * b.num) * (a.den : Int) =
       a.num * (((a.den * b.num.toNat) * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hto]
  rw [scInt_mul_right_comm (a.num * (b.den : Int)) b.num (a.den : Int)]
  rw [Int.mul_assoc a.num (b.den : Int) (a.den : Int)]
  rw [Int.mul_assoc a.num ((b.den : Int) * (a.den : Int)) b.num]
  apply congrArg (fun z => a.num * z)
  rw [Int.mul_comm (b.den : Int) (a.den : Int), Int.mul_comm ((a.den : Int) * (b.den : Int)) b.num]
  rw [← Int.mul_assoc, Int.mul_comm b.num (a.den : Int)]

theorem scMul_divPos_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul b (RatQ.divPos a b hb)) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv b _) (scDivPos_mul_cancel a b hb)

theorem scDivPos_le_divPos_right {a b c : RatQ} (h : RatQ.le a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.le (RatQ.divPos a c hc) (RatQ.divPos b c hc) := by
  rw [RatQ.divPos_le_iff a c (RatQ.divPos b c hc) hc]
  exact scLe_of_eqv_right h (RatQ.eqv_symm (scDivPos_mul_cancel b c hc))

theorem scDivPos_eqv_congr {a1 a2 b1 b2 : RatQ}
    (ha : RatQ.eqv a1 a2) (hb : RatQ.eqv b1 b2)
    (hb1 : RatQ.lt RatQ.zero b1) (hb2 : RatQ.lt RatQ.zero b2) :
    RatQ.eqv (RatQ.divPos a1 b1 hb1) (RatQ.divPos a2 b2 hb2) := by
  have h2 : RatQ.eqv (RatQ.mul (RatQ.divPos a2 b2 hb2) b1) a1 :=
    RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl _) hb)
      (RatQ.eqv_trans (scDivPos_mul_cancel a2 b2 hb2) (RatQ.eqv_symm ha))
  apply RatQ.le_antisymm_eqv
  · rw [RatQ.divPos_le_iff a1 b1 (RatQ.divPos a2 b2 hb2) hb1]
    exact RatQ.le_of_eqv (RatQ.eqv_symm h2)
  · rw [RatQ.le_divPos_iff a1 b1 (RatQ.divPos a2 b2 hb2) hb1]
    exact RatQ.le_of_eqv h2

theorem scOne_divPos_anti {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b)
    (hab : RatQ.le a b) :
    RatQ.le (RatQ.divPos RatQ.one b hb) (RatQ.divPos RatQ.one a ha) := by
  rw [RatQ.divPos_le_iff RatQ.one b (RatQ.divPos RatQ.one a ha) hb]
  have h1 : RatQ.le (RatQ.mul (RatQ.divPos RatQ.one a ha) a)
                    (RatQ.mul (RatQ.divPos RatQ.one a ha) b) :=
    RatQ.mul_le_mul_of_nonneg_left hab (RatQ.divPos_nonneg (by decide) ha)
  exact scLe_of_eqv_left (RatQ.eqv_symm (scDivPos_mul_cancel RatQ.one a ha)) h1

theorem scDivPos_mul_divPos {a b c d : RatQ}
    (hb : RatQ.lt RatQ.zero b) (hd : RatQ.lt RatQ.zero d) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) (RatQ.divPos c d hd))
             (RatQ.divPos (RatQ.mul a c) (RatQ.mul b d) (scMul_pos hb hd)) := by
  have hbd := scMul_pos hb hd
  have hL : RatQ.eqv (RatQ.mul (RatQ.mul (RatQ.divPos a b hb) (RatQ.divPos c d hd)) (RatQ.mul b d))
                     (RatQ.mul a c) := by
    have hrearr :
        RatQ.eqv (RatQ.mul (RatQ.mul (RatQ.divPos a b hb) (RatQ.divPos c d hd)) (RatQ.mul b d))
                 (RatQ.mul (RatQ.mul (RatQ.divPos a b hb) b) (RatQ.mul (RatQ.divPos c d hd) d)) := by
      have s1 := scMul_assoc (RatQ.divPos a b hb) (RatQ.divPos c d hd) (RatQ.mul b d)
      have s2 : RatQ.eqv (RatQ.mul (RatQ.divPos c d hd) (RatQ.mul b d))
                         (RatQ.mul b (RatQ.mul (RatQ.divPos c d hd) d)) :=
        RatQ.eqv_trans (RatQ.eqv_symm (scMul_assoc _ b d))
          (RatQ.eqv_trans (scEqv_mul_congr (RatQ.mul_comm_eqv _ b) (RatQ.eqv_refl d))
            (scMul_assoc b _ d))
      exact RatQ.eqv_trans s1
        (RatQ.eqv_trans (scEqv_mul_congr (RatQ.eqv_refl _) s2) (RatQ.eqv_symm (scMul_assoc _ b _)))
    exact RatQ.eqv_trans hrearr
      (scEqv_mul_congr (scDivPos_mul_cancel a b hb) (scDivPos_mul_cancel c d hd))
  apply RatQ.le_antisymm_eqv
  · rw [RatQ.le_divPos_iff (RatQ.mul a c) (RatQ.mul b d) _ hbd]
    exact RatQ.le_of_eqv hL
  · rw [RatQ.divPos_le_iff (RatQ.mul a c) (RatQ.mul b d) _ hbd]
    exact RatQ.le_of_eqv (RatQ.eqv_symm hL)

/-! ### `sumFinRatQ`, `scSumList`, `scProdList` & `scPow` Bridges -/

theorem scSumFinRatQ_congr {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i, RatQ.eqv (f i) (g i)) :
    RatQ.eqv (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ k ih =>
    exact scEqv_add_congr
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨k, Nat.lt_succ_self k⟩)

theorem scSumFinRatQ_le_sum {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i, RatQ.le (f i) (g i)) :
    RatQ.le (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ k ih =>
    exact RatQ.add_le_add
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨k, Nat.lt_succ_self k⟩)

theorem scSumFinRatQ_add {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.add (f i) (g i)))
             (RatQ.add (sumFinRatQ f) (sumFinRatQ g)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (scAdd_zero RatQ.zero)
  | succ k ih =>
    have hsub := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hrearr : ∀ a b c d : RatQ,
        RatQ.eqv (RatQ.add (RatQ.add a b) (RatQ.add c d))
                 (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
      intro a b c d
      have s1 := scAdd_assoc a b (RatQ.add c d)
      have s2 := scEqv_add_congr (RatQ.eqv_refl a) (RatQ.eqv_symm (scAdd_assoc b c d))
      have s3 := scEqv_add_congr (RatQ.eqv_refl a)
                   (scEqv_add_congr (RatQ.add_comm_eqv b c) (RatQ.eqv_refl d))
      have s4 := scEqv_add_congr (RatQ.eqv_refl a) (scAdd_assoc c b d)
      have s5 := RatQ.eqv_symm (scAdd_assoc a c (RatQ.add b d))
      exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4 s5)))
    exact RatQ.eqv_trans
      (scEqv_add_congr hsub (RatQ.eqv_refl _))
      (hrearr _ _ _ _)

theorem scSumFinRatQ_sub {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.sub (f i) (g i)))
             (RatQ.sub (sumFinRatQ f) (sumFinRatQ g)) := by
  induction n with
  | zero =>
    show RatQ.eqv RatQ.zero (RatQ.sub RatQ.zero RatQ.zero)
    exact RatQ.eqv_symm (scSub_self RatQ.zero)
  | succ k ih =>
    have hsub := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hneg : ∀ a b c d : RatQ,
        RatQ.eqv (RatQ.add (RatQ.sub a b) (RatQ.sub c d))
                 (RatQ.sub (RatQ.add a c) (RatQ.add b d)) := by
      intro a b c d
      have hrearr :
          RatQ.eqv (RatQ.add (RatQ.add a (RatQ.neg b)) (RatQ.add c (RatQ.neg d)))
                   (RatQ.add (RatQ.add a c) (RatQ.add (RatQ.neg b) (RatQ.neg d))) := by
        have s1 := scAdd_assoc a (RatQ.neg b) (RatQ.add c (RatQ.neg d))
        have s2 := scEqv_add_congr (RatQ.eqv_refl a) (RatQ.eqv_symm (scAdd_assoc (RatQ.neg b) c (RatQ.neg d)))
        have s3 := scEqv_add_congr (RatQ.eqv_refl a)
                     (scEqv_add_congr (RatQ.add_comm_eqv (RatQ.neg b) c) (RatQ.eqv_refl (RatQ.neg d)))
        have s4 := scEqv_add_congr (RatQ.eqv_refl a) (scAdd_assoc c (RatQ.neg b) (RatQ.neg d))
        have s5 := RatQ.eqv_symm (scAdd_assoc a c (RatQ.add (RatQ.neg b) (RatQ.neg d)))
        exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4 s5)))
      exact RatQ.eqv_trans hrearr
        (scEqv_add_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (scNeg_add b d)))
    exact RatQ.eqv_trans (scEqv_add_congr hsub (RatQ.eqv_refl _)) (hneg _ _ _ _)

theorem scSumFinRatQ_mul_left {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.mul c (f i))) (RatQ.mul c (sumFinRatQ f)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (scMul_zero c)
  | succ k ih =>
    have hsub := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    exact RatQ.eqv_trans (scEqv_add_congr hsub (RatQ.eqv_refl _)) (RatQ.eqv_symm (scMul_add c _ _))

theorem scSumFinRatQ_mul_right {n : Nat} (f : Fin n → RatQ) (c : RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (f i) c)) (RatQ.mul (sumFinRatQ f) c) := by
  exact RatQ.eqv_trans
    (scSumFinRatQ_congr (fun i => RatQ.mul_comm_eqv (f i) c))
    (RatQ.eqv_trans (scSumFinRatQ_mul_left c f) (RatQ.mul_comm_eqv c (sumFinRatQ f)))

theorem scSumFinRatQ_const (n : Nat) (c : RatQ) :
    RatQ.eqv (sumFinRatQ (fun _ : Fin n => c)) (RatQ.mul (RatQ.ofNat n) c) := by
  induction n with
  | zero => exact RatQ.eqv_symm (scZero_mul c)
  | succ k ih =>
    have hnat : RatQ.eqv (RatQ.ofNat (k + 1)) (RatQ.add (RatQ.ofNat k) RatQ.one) := by
      show ((k + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int) =
           ((k : Int) * ((1 : Nat) : Int) + 1 * ((1 : Nat) : Int)) * ((1 : Nat) : Int)
      rw [Int.natCast_add, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
    exact RatQ.eqv_trans
      (scEqv_add_congr ih (RatQ.eqv_symm (scOne_mul c)))
      (RatQ.eqv_trans (RatQ.eqv_symm (scAdd_mul (RatQ.ofNat k) RatQ.one c))
        (scEqv_mul_congr (RatQ.eqv_symm hnat) (RatQ.eqv_refl c)))

theorem scSumFinRatQ_swap {m n : Nat} (f : Fin m → Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => sumFinRatQ (fun j => f i j)))
             (sumFinRatQ (fun j => sumFinRatQ (fun i => f i j))) := by
  induction m with
  | zero =>
    have h0 : RatQ.eqv (sumFinRatQ (fun _ : Fin n => RatQ.zero)) RatQ.zero :=
      RatQ.eqv_trans (scSumFinRatQ_const n RatQ.zero) (scMul_zero (RatQ.ofNat n))
    exact RatQ.eqv_symm h0
  | succ k ih =>
    have hih := ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)
    exact RatQ.eqv_trans
      (scEqv_add_congr hih (RatQ.eqv_refl _))
      (RatQ.eqv_symm (scSumFinRatQ_add _ _))

theorem scSumList_nonneg (xs : List RatQ) (h : ∀ x, x ∈ xs → RatQ.le RatQ.zero x) :
    RatQ.le RatQ.zero (scSumList xs) := by
  induction xs with
  | nil => exact RatQ.le_refl RatQ.zero
  | cons hd tl ih =>
    have hhd := h hd (List.Mem.head tl)
    have htl := ih (fun x hx => h x (List.Mem.tail hd hx))
    exact scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero RatQ.zero)) (RatQ.add_le_add hhd htl)

theorem scSumList_append (xs ys : List RatQ) :
    RatQ.eqv (scSumList (xs ++ ys)) (RatQ.add (scSumList xs) (scSumList ys)) := by
  induction xs with
  | nil => exact RatQ.eqv_symm (scZero_add (scSumList ys))
  | cons hd tl ih =>
    exact RatQ.eqv_trans (scEqv_add_congr (RatQ.eqv_refl hd) ih)
      (RatQ.eqv_symm (scAdd_assoc hd (scSumList tl) (scSumList ys)))

theorem scProdList_nonneg (xs : List RatQ) (h : ∀ x, x ∈ xs → RatQ.le RatQ.zero x) :
    RatQ.le RatQ.zero (scProdList xs) := by
  induction xs with
  | nil => decide
  | cons hd tl ih =>
    exact RatQ.mul_nonneg (h hd (List.Mem.head tl)) (ih (fun x hx => h x (List.Mem.tail hd hx)))

theorem scPow_nonneg {a : RatQ} (ha : RatQ.le RatQ.zero a) (n : Nat) :
    RatQ.le RatQ.zero (scPow a n) := by
  induction n with
  | zero => show RatQ.le RatQ.zero RatQ.one; decide
  | succ k ih => exact RatQ.mul_nonneg ha ih

theorem scPow_pos {a : RatQ} (ha : RatQ.lt RatQ.zero a) (n : Nat) :
    RatQ.lt RatQ.zero (scPow a n) := by
  induction n with
  | zero => show RatQ.lt RatQ.zero RatQ.one; decide
  | succ k ih => exact scMul_pos ha ih

theorem scPow_le_one {a : RatQ} (ha0 : RatQ.le RatQ.zero a) (ha1 : RatQ.le a RatQ.one) (n : Nat) :
    RatQ.le (scPow a n) RatQ.one := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.one
  | succ k ih =>
    exact RatQ.le_trans
      (scLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_left ih ha0) (scMul_one a))
      ha1

theorem scPow_anti {a : RatQ} (ha0 : RatQ.le RatQ.zero a) (ha1 : RatQ.le a RatQ.one) (n : Nat) :
    RatQ.le (scPow a (n + 1)) (scPow a n) := by
  have h := RatQ.mul_le_mul_of_nonneg_right ha1 (scPow_nonneg ha0 n)
  exact scLe_of_eqv_right h (scOne_mul (scPow a n))

theorem scHarmonic_pos (n : Nat) (hn : 0 < n) : RatQ.lt RatQ.zero (scHarmonic n) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k =>
    induction k with
    | zero => decide
    | succ m ih =>
      have hprev : RatQ.lt RatQ.zero (scHarmonic (m + 1)) := ih (Nat.zero_lt_succ m)
      have hterm : RatQ.le RatQ.zero (scInvNatSucc (m + 1)) := by
        show (0 : Int) * ((m + 2 : Nat) : Int) ≤ 1 * ((1 : Nat) : Int)
        rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
        decide
      have hadd := RatQ.add_le_add (RatQ.le_refl (scHarmonic (m + 1))) hterm
      exact RatQ.lt_of_lt_of_le hprev (scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero _)) hadd)

end SkillCert.Core
