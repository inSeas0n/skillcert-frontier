/-
  SkillCert.Spec.LineageELond — Tier-2 Exact Rational Model for Lineage α-Spending (Props. 3, 5)
  and Online e-LOND Library FDR Control (Sec. 4.3, Appendix E).
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Core

namespace SkillCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open SkillCert.Core

/-- Lineage exam level `a_k = α · q_k` from global error budget `α` and schedule weight `q_k`. -/
def lineageLevel (alpha qk : RatQ) : RatQ :=
  RatQ.mul alpha qk

/-- Online e-LOND exam level `α_t = α · γ_t · (R_{t-1} + 1)` (Sec. 4.3, Xu & Ramdas 2024). -/
def elondLevel (alpha gammaT : RatQ) (prevAdmissions : Nat) : RatQ :=
  RatQ.mul (RatQ.mul alpha gammaT) (RatQ.ofNat (prevAdmissions + 1))

/-- Deployed combined exam level `α̃_{t,k} = min(α_t, α · γ_k^{lin})` (Prop. 3). -/
def deployedLevel (alpha gammaT gammaLinK : RatQ) (prevAdmissions : Nat) : RatQ :=
  RatQ.minQ (elondLevel alpha gammaT prevAdmissions) (lineageLevel alpha gammaLinK)

/-- Exact finite survival product `∏_{k=0}^{n-1} (1 - a_k)` (Prop. 5). -/
def survivalProd : {n : Nat} → (Fin n → RatQ) → RatQ
  | 0, _ => RatQ.one
  | k + 1, a =>
    RatQ.mul (survivalProd (fun i : Fin k => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
             (RatQ.sub RatQ.one (a ⟨k, Nat.lt_succ_self k⟩))

/-- Exact cumulative lineage failure probability `1 - ∏_{k=0}^{n-1} (1 - a_k)` under independent exams. -/
def lineageFailProb {n : Nat} (a : Fin n → RatQ) : RatQ :=
  RatQ.sub RatQ.one (survivalProd a)

/-- Constant per-exam size `σ` resubmitted `K` times: `1 - (1 - σ)^K` (Prop. 5(b)). -/
def constResubFailProb (sigma : RatQ) (kAttempts : Nat) : RatQ :=
  RatQ.sub RatQ.one (scPow (RatQ.sub RatQ.one sigma) kAttempts)

/-- Per-exam null FDP contribution `1{admit_t} / R` (0 when not admitted). -/
def examFdpTerm (admitted : Bool) (totalAdmit : Nat) (hR : 0 < totalAdmit) : RatQ :=
  if admitted then
    RatQ.divPos RatQ.one (RatQ.ofNat totalAdmit) (by
      show (0 : Int) * 1 < (totalAdmit : Int) * 1
      rw [Int.zero_mul, Int.mul_one]
      exact Int.natCast_pos.mpr hR)
  else RatQ.zero

/-- Predictable e-LOND level computation over a finite registry admission history prefix:
    only depends on `hist.take (t - 1)`, ensuring invariance to future exam outcomes. -/
def countTrue : List Bool → Nat
  | [] => 0
  | true :: rest => countTrue rest + 1
  | false :: rest => countTrue rest

def predictableElondLevel (alpha gammaT : RatQ) (tPrev : Nat) (fullHistory : List Bool) : RatQ :=
  elondLevel alpha gammaT (countTrue (fullHistory.take tPrev))

/-- Decidable lineage schedule check: all weights `≥ 0` and sum `≤ 1` via `ConstellationCore.CertComb.checkAll`. -/
def checkLineageSchedule (qs : List RatQ) : Bool :=
  ConstellationCore.CertComb.checkAll (fun q => RatQ.bleRat RatQ.zero q) qs &&
  RatQ.bleRat (scSumList qs) RatQ.one

end SkillCert.Spec
