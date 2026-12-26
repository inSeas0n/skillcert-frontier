/-
  SkillCert.Spec.BettingMartingale — Tier-2 Executable Model for Paired-Arm Betting Wealth,
  Futility Stopping & Discrete Finite-Horizon Ville Filtration Trees (Prop. 1, Sec. 4.2).
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Core

namespace SkillCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open SkillCert.Core

/-- Rescaled paired difference `X_i = (D_i + 1) / 2` (Sec. 4.2). -/
def scoreX (d : RatQ) : RatQ :=
  RatQ.half (RatQ.add d RatQ.one)

/-- Null mean threshold `m_0 = (1 + δ) / 2` (Sec. 4.2). -/
def nullM0 (delta : RatQ) : RatQ :=
  RatQ.half (RatQ.add RatQ.one delta)

/-- Single-step betting factor `1 + λ · (X - m_0)` (Eq. 3). -/
def betFactor (lam x m0 : RatQ) : RatQ :=
  RatQ.add RatQ.one (RatQ.mul lam (RatQ.sub x m0))

/-- Single-step downward futility factor `1 - λ_f · (X - m_f)` (Sec. 4.2). -/
def futilityFactor (lamF x mF : RatQ) : RatQ :=
  RatQ.sub RatQ.one (RatQ.mul lamF (RatQ.sub x mF))

/-- Multiplicative wealth evolution `K_n = ∏_{i=1}^n (1 + λ_i (X_i - m_0))` from initial `k0`. -/
def wealthPath (k0 m0 : RatQ) : List (RatQ × RatQ) → RatQ
  | [] => k0
  | (lam, x) :: rest => wealthPath (RatQ.mul k0 (betFactor lam x m0)) m0 rest

/-- Multiplicative futility wealth evolution `K^f_n = ∏_{i=1}^n (1 - λ^f_i (X_i - m_f))`. -/
def futilityPath (k0 mF : RatQ) : List (RatQ × RatQ) → RatQ
  | [] => k0
  | (lamF, x) :: rest => futilityPath (RatQ.mul k0 (futilityFactor lamF x mF)) mF rest

/-- Decidable check for admissible betting fraction `0 ≤ λ ∧ λ · m_0 ≤ 1`. -/
def checkAdmissibleBet (lam m0 : RatQ) : Bool :=
  RatQ.bleRat RatQ.zero lam && RatQ.bleRat (RatQ.mul lam m0) RatQ.one

/-- Exact finite-horizon betting filtration tree encoding ANY adaptive stopping rule `τ ≤ N`
    (including futility stopping), predictable bets `λ_i`, and conditional distributions `P(· | F_{i-1})`. -/
inductive BettingTree where
  | stop (wealth : RatQ) (admitted : Bool) (futility : Bool) : BettingTree
  | step (wealth : RatQ) (lam : RatQ) (m0 : RatQ)
         (branches : List (RatQ × RatQ × BettingTree)) : BettingTree

/-- Root wealth of a `BettingTree`. -/
def BettingTree.rootWealth : BettingTree → RatQ
  | .stop w _ _ => w
  | .step w _ _ _ => w

mutual
/-- Exact expected stopped wealth `E[K_τ]` over a finite-horizon `BettingTree`. -/
def treeExpWealth : BettingTree → RatQ
  | .stop w _ _ => w
  | .step _ _ _ bs => treeBranchesExpWealth bs

def treeBranchesExpWealth : List (RatQ × RatQ × BettingTree) → RatQ
  | [] => RatQ.zero
  | (p, _, child) :: rest =>
    RatQ.add (RatQ.mul p (treeExpWealth child)) (treeBranchesExpWealth rest)
end

mutual
/-- Exact admission probability `P(admit)` over a finite-horizon `BettingTree`. -/
def treeAdmitProb : BettingTree → RatQ
  | .stop _ admitted _ => if admitted then RatQ.one else RatQ.zero
  | .step _ _ _ bs => treeBranchesAdmitProb bs

def treeBranchesAdmitProb : List (RatQ × RatQ × BettingTree) → RatQ
  | [] => RatQ.zero
  | (p, _, child) :: rest =>
    RatQ.add (RatQ.mul p (treeAdmitProb child)) (treeBranchesAdmitProb rest)
end

/- Apply a futility predicate to every leaf of a `BettingTree`: futility only removes admissions. -/
mutual
def applyFutilityMask (mask : RatQ → Bool) : BettingTree → BettingTree
  | .stop w admitted fut =>
    if mask w then .stop w false true else .stop w admitted fut
  | .step w lam m0 bs =>
    .step w lam m0 (applyFutilityMaskBranches mask bs)

def applyFutilityMaskBranches (mask : RatQ → Bool) :
    List (RatQ × RatQ × BettingTree) → List (RatQ × RatQ × BettingTree)
  | [] => []
  | (p, x, child) :: rest =>
    (p, x, applyFutilityMask mask child) :: applyFutilityMaskBranches mask rest
end

/-- Expected value `∑ p_i · x_i` of a discrete conditional outcome branch list. -/
def branchMeanX : List (RatQ × RatQ × BettingTree) → RatQ
  | [] => RatQ.zero
  | (p, x, _) :: rest => RatQ.add (RatQ.mul p x) (branchMeanX rest)

/-- Total probability mass `∑ p_i` of a discrete conditional outcome branch list. -/
def branchProbSum : List (RatQ × RatQ × BettingTree) → RatQ
  | [] => RatQ.zero
  | (p, _, _) :: rest => RatQ.add p (branchProbSum rest)

/-- Expected next-step wealth `∑ p_i · w · (1 + λ(x_i - m_0))` of a conditional branch list. -/
def branchNextExpWealth (w lam m0 : RatQ) : List (RatQ × RatQ × BettingTree) → RatQ
  | [] => RatQ.zero
  | (p, x, _) :: rest =>
    RatQ.add (RatQ.mul p (RatQ.mul w (betFactor lam x m0))) (branchNextExpWealth w lam m0 rest)

/-- Semantic validity of a finite-horizon null betting tree at level `α`:
    nonnegative wealth, admissible predictable bets, conditional null `E[X_i | F_{i-1}] ≤ m_0`,
    and threshold-sound admission (`admit → α · w ≥ 1`, `futility → ¬admit`). -/
inductive ValidNullBettingTree (alpha : RatQ) : BettingTree → Prop where
  | stop {w : RatQ} {admitted fut : Bool}
      (hw : RatQ.le RatQ.zero w)
      (hadmit : admitted = true → RatQ.le RatQ.one (RatQ.mul alpha w))
      (hfut : fut = true → admitted = false) :
      ValidNullBettingTree alpha (.stop w admitted fut)
  | step {w lam m0 : RatQ} {bs : List (RatQ × RatQ × BettingTree)}
      (hw : RatQ.le RatQ.zero w)
      (hm0pos : RatQ.lt RatQ.zero m0)
      (hm0lt1 : RatQ.lt m0 RatQ.one)
      (hbet : AdmissibleBetSpec lam m0)
      (hpNonneg : ∀ br, br ∈ bs → RatQ.le RatQ.zero br.1)
      (hxUnit : ∀ br, br ∈ bs → RatQ.le RatQ.zero br.2.1 ∧ RatQ.le br.2.1 RatQ.one)
      (hsum1 : RatQ.eqv (branchProbSum bs) RatQ.one)
      (hnull : RatQ.le (branchMeanX bs) m0)
      (hchildRoot : ∀ br, br ∈ bs →
        RatQ.eqv br.2.2.rootWealth (RatQ.mul w (betFactor lam br.2.1 m0)))
      (hchildValid : ∀ br, br ∈ bs → ValidNullBettingTree alpha br.2.2) :
      ValidNullBettingTree alpha (.step w lam m0 bs)

end SkillCert.Spec
