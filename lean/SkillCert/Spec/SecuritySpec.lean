/-
  SkillCert.Spec.SecuritySpec — Tier-1 Normative Declarative Specification
  Imports ONLY vendored `Vendor.ConstellationCoreSingle` (zero Tier-2 project imports).
  Pure `Prop` declarations with zero `ite` branches inside `Prop` and zero orphaned specs.
  Grounded verbatim in Sai Praveen Chettupalli & Narahara C. Dingari (arXiv:2611.40028, 2026-11-29),
  "Certifying That an Agent Skill Helps: Anytime-Valid, Resubmission-Proof and Verifiable
  Admission for Skill Registries".
-/
import Vendor.ConstellationCoreSingle

namespace SkillCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.RatInterval

/-- Paired-arm score transform `X = (D + 1) / 2 ∈ [0, 1]` and null mean `m_0 = (1 + δ) / 2 ∈ (0, 1)`
    (Sec. 4.2; `δ ∈ (-1, 1)` generalizes Eq. (2)'s `δ ≥ 0`). -/
def PairedScoreSpec (d x delta m0 : RatQ) : Prop :=
  RatQ.eqv x (RatQ.half (RatQ.add d RatQ.one)) ∧
  RatQ.eqv m0 (RatQ.half (RatQ.add RatQ.one delta)) ∧
  RatQ.le RatQ.zero x ∧ RatQ.le x RatQ.one ∧
  RatQ.lt RatQ.zero m0 ∧ RatQ.lt m0 RatQ.one

/-- Admissible one-sided betting fraction `0 ≤ λ ≤ 1 / m_0` for composite null
    `H_0: E[X_i | F_{i-1}] ≤ m_0` (Prop. 1), specializing Waudby-Smith & Ramdas (2024)'s
    two-sided betting interval `(-1 / (1 - m_0), 1 / m_0)` to nonnegative wealth factors. -/
def AdmissibleBetSpec (lam m0 : RatQ) : Prop :=
  RatQ.le RatQ.zero lam ∧ RatQ.le (RatQ.mul lam m0) RatQ.one

/-- One-step nonnegative test supermartingale condition `0 ≤ K_prev` and `E[K_next | F] ≤ K_prev` (Prop. 1). -/
def SupermartingaleStepSpec (kPrev kNextExp : RatQ) : Prop :=
  RatQ.le RatQ.zero kPrev ∧ RatQ.le kNextExp kPrev

/-- Discrete finite-horizon Ville type-I error guarantee `P(admit) ≤ α` (Prop. 1). -/
def VilleAdmitBoundSpec (alpha admitProb : RatQ) : Prop :=
  RatQ.le admitProb alpha

/-- Stopped e-BH collapse threshold: admitting `k` of `m` stopped exams requires
    `k · (1 + λ_bar · (1 - m_0)) > m` (Remark 2). -/
def StoppedEBHThresholdSpec (m k : Nat) (lamBar m0 : RatQ) : Prop :=
  RatQ.lt (RatQ.ofNat m)
    (RatQ.mul (RatQ.ofNat k) (RatQ.add RatQ.one (RatQ.mul lamBar (RatQ.sub RatQ.one m0))))

/-- Lineage alpha-spending validity: nonnegative weights summing `≤ 1` cap total spend at `α` (Props. 3, 5). -/
def LineageSpendingSpec {n : Nat} (alpha : RatQ) (q : Fin n → RatQ) : Prop :=
  (∀ i : Fin n, RatQ.le RatQ.zero (q i)) ∧
  RatQ.le (sumFinRatQ q) RatQ.one ∧
  RatQ.le (sumFinRatQ (fun i => RatQ.mul alpha (q i))) alpha

/-- Simultaneous deployed level cap `α̃ ≤ α_t` (e-LOND) and `α̃ ≤ α_lin` (lineage spending) (Prop. 3). -/
def DeployedLevelCapSpec (alphaELond alphaLin deployed : RatQ) : Prop :=
  RatQ.le deployed alphaELond ∧ RatQ.le deployed alphaLin

/-- Constructive Gibbs nonnegativity for probability `π` against positive sub-probability `q` (Thm. 7). -/
def GibbsKLNonnegSpec {n : Nat} (pi q : Fin n → RatQ) (klVal : RatQ) : Prop :=
  (∀ i : Fin n, RatQ.le RatQ.zero (pi i)) ∧
  RatQ.eqv (sumFinRatQ pi) RatQ.one ∧
  (∀ i : Fin n, RatQ.lt RatQ.zero (q i)) ∧
  RatQ.le (sumFinRatQ q) RatQ.one →
  RatQ.le RatQ.zero klVal

/-- Exact Eq. (4) price of resubmission-proofness enclosure `K_inf · C ∈ [L_bar, L_bar + log(1/m_0)]` (Thm. 7). -/
def ResubmissionPriceSpec (kInfCost : RatQ) (priceBound : QInterval) : Prop :=
  RatInterval.contains priceBound kInfCost

/-- Strict commit-before-reveal log height order `b_0 < b_1 < b_2 < b_3` (Sec. 4.1, Alg. 1). -/
def CommitRevealOrderSpec (bReg bCommit bBeacon bReveal : Nat) : Prop :=
  bReg < bCommit ∧ bCommit < bBeacon ∧ bBeacon < bReveal

/-- Anti-Goodhart Dual-TCB dominance: ex-vendor Tier-1 ≤ 5% strictly implies inclusive ≤ 5%. -/
def AntiGoodhartDualTcbSpec (tier1 owned vendor : Nat) : Prop :=
  tier1 * 100 ≤ 5 * owned → tier1 * 100 ≤ 5 * (owned + vendor)

end SkillCert.Spec
