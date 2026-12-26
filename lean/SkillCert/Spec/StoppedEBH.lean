/-
  SkillCert.Spec.StoppedEBH — Tier-2 Exact Rational Model for Remark 2 (Stopped e-BH Collapse).
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Spec.BettingMartingale
import SkillCert.Core

namespace SkillCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open SkillCert.Core

/-- Maximum one-step overshoot multiplier `1 + λ_bar · (1 - m_0)` under bet cap `λ_bar` (Remark 2). -/
def stoppedOvershootFactor (lamBar m0 : RatQ) : RatQ :=
  RatQ.add RatQ.one (RatQ.mul lamBar (RatQ.sub RatQ.one m0))

/-- Exact stopped e-value strict ceiling `(1 + λ_bar · (1 - m_0)) / α` (Remark 2). -/
def stoppedEValCeiling (alpha lamBar m0 : RatQ) (halpha : RatQ.lt RatQ.zero alpha) : RatQ :=
  RatQ.divPos (stoppedOvershootFactor lamBar m0) alpha halpha

/-- Exact e-BH admission threshold `m / (α · k)` for admitting `k` out of `m` exams. -/
def ebhThreshold (m k : Nat) (alpha : RatQ) (hk : 0 < k) (halpha : RatQ.lt RatQ.zero alpha) : RatQ :=
  have hkPos : RatQ.lt RatQ.zero (RatQ.ofNat k) := by
    show (0 : Int) * 1 < (k : Int) * 1
    rw [Int.zero_mul, Int.mul_one]
    exact Int.natCast_pos.mpr hk
  RatQ.divPos (RatQ.ofNat m) (RatQ.mul alpha (RatQ.ofNat k)) (scMul_pos halpha hkPos)

/-- Count how many e-values in `es` clear the e-BH `k`-admission bar `α · k · e ≥ m`. -/
def ebhCountClearing (m k : Nat) (alpha : RatQ) : List RatQ → Nat
  | [] => 0
  | e :: rest =>
    (if RatQ.bleRat (RatQ.ofNat m) (RatQ.mul (RatQ.mul alpha (RatQ.ofNat k)) e) then 1 else 0) +
    ebhCountClearing m k alpha rest

/-- Decidable check: does e-BH at level `α` over `m` exams admit `k ≥ 1` exams? -/
def ebhCanAdmitK (m k : Nat) (alpha : RatQ) (es : List RatQ) : Bool :=
  decide (0 < k) && decide (k ≤ ebhCountClearing m k alpha es)

/-- Auxiliary scan finding the largest `k ≤ m` accepted by e-BH (`0` means nothing admitted). -/
def ebhAdmitCountAux (m : Nat) (alpha : RatQ) (es : List RatQ) : Nat → Nat
  | 0 => 0
  | k + 1 => if ebhCanAdmitK m (k + 1) alpha es then k + 1 else ebhAdmitCountAux m alpha es k

/-- Exact e-BH discovery count over `es` (`m = es.length`). -/
def ebhAdmitCount (alpha : RatQ) (es : List RatQ) : Nat :=
  ebhAdmitCountAux es.length alpha es es.length

/-- Decidable Remark-2 fraction check: strictly more than `m / (1 + λ_bar · (1 - m_0))` crossed. -/
def checkStoppedEBHFeasible (m k : Nat) (lamBar m0 : RatQ) : Bool :=
  RatQ.bltRat (RatQ.ofNat m) (RatQ.mul (RatQ.ofNat k) (stoppedOvershootFactor lamBar m0))

end SkillCert.Spec
