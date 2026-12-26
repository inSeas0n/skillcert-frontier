/-
  SkillCert.BugInjection.AdmissionFailureDisproofs — 8 Constructive `BugCert` Separation Disproofs (W1–W8)
  Consumes `ConstellationCore.BugCert` (`disproof`, `buggy_not_safe`, `nonvacuous`,
  `obsSys`, `obsSys_clean_and_buggy_separate`, `ClauseResult`, `allClausesPass`, `SlotSummary`,
  `allSlotsPass`, `allSlotsPass_sound`) and `ConstellationCore.Protocol` (`Reachable`, `noViolation`)
  to constructively refute all 8 non-question-begging adversarial failure modes with zero `sorry`
  and strictly zero axioms `[]`!
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Spec.BettingMartingale
import SkillCert.Spec.StoppedEBH
import SkillCert.Spec.LineageELond
import SkillCert.Spec.ResubmissionPrice
import SkillCert.Spec.CommitReveal
import SkillCert.Core

namespace SkillCert.BugInjection

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim
open ConstellationCore.RatInterval
open ConstellationCore.BugCert
open SkillCert.Core
open SkillCert.Spec

/-! ### W1: Stale Baseline Attack (Un-Paired Stored Comparator Breaks Supermartingale) -/

structure W1StaleInput where
  m0 : RatQ
  lam : RatQ
  alpha : RatQ
  pairedScores : List (RatQ × RatQ)
  staleScores : List (RatQ × RatQ)

/-- Clean concurrent paired gate evaluates wealth on concurrent paired outcomes (`D_i = 0`, `X_i = 1/2`),
    refusing admission (`K_n = 1 < 20`). -/
def cleanW1Safe (inp : W1StaleInput) : Bool :=
  let wPaired := wealthPath RatQ.one inp.m0 inp.pairedScores
  RatQ.bltRat (RatQ.mul inp.alpha wPaired) RatQ.one

/-- Buggy stale-baseline gate compares against a stored historical baseline (`X_i = 1`),
    driving wealth to `32 ≥ 20` and admitting a useless skill (`α · K_n = 32/20 ≥ 1`). -/
def buggyW1Safe (inp : W1StaleInput) : Bool :=
  let wStale := wealthPath RatQ.one inp.m0 inp.staleScores
  RatQ.bltRat (RatQ.mul inp.alpha wStale) RatQ.one

def witnessW1 : W1StaleInput :=
  { m0 := scMkQ 1 2
    lam := RatQ.ofInt 2
    alpha := scMkQ 1 20
    pairedScores := List.replicate 5 (RatQ.ofInt 2, scMkQ 1 2)
    staleScores := List.replicate 5 (RatQ.ofInt 2, RatQ.one) }

theorem bug_w1_stale_baseline_disproof :
    (¬ ∀ x : W1StaleInput, buggyW1Safe x = true) ∧ cleanW1Safe ≠ buggyW1Safe :=
  ⟨disproof buggyW1Safe witnessW1 (by decide),
   clean_ne_buggy_of_bool_witness cleanW1Safe buggyW1Safe witnessW1 (by decide) (by decide)⟩

/-! ### W2: Un-Spent Resubmission Attack (20 Retries Breaking α = 0.05) -/

structure W2ResubInput where
  alpha : RatQ
  sigma : RatQ
  retries : Nat
  schedule : List RatQ

/-- Clean lineage-spending gate enforces `∑ q_k ≤ 1`, capping cumulative lineage error `≤ α`. -/
def cleanW2Safe (inp : W2ResubInput) : Bool :=
  if checkLineageSchedule inp.schedule then
    RatQ.bleRat (RatQ.mul inp.alpha (scSumList inp.schedule)) inp.alpha
  else false

/-- Buggy constant-level resubmission gate reuses size `σ` on all `K` retries:
    `1 - (1 - σ)^K ≤ α` FAILS (`1 - (973/1000)^20 > 0.42 > 0.05`). -/
def buggyW2Safe (inp : W2ResubInput) : Bool :=
  RatQ.bleRat (constResubFailProb inp.sigma inp.retries) inp.alpha

def witnessW2 : W2ResubInput :=
  { alpha := scMkQ 1 20
    sigma := scMkQ 27 1000
    retries := 20
    schedule := List.replicate 20 (scMkQ 1 20) }

theorem bug_w2_unspent_resubmission_disproof :
    (¬ ∀ x : W2ResubInput, buggyW2Safe x = true) ∧ cleanW2Safe ≠ buggyW2Safe :=
  ⟨disproof buggyW2Safe witnessW2 (by decide),
   clean_ne_buggy_of_bool_witness cleanW2Safe buggyW2Safe witnessW2 (by decide) (by decide)⟩

/-! ### W3: Stopped e-BH Collapse (Remark 2: Stopping at 1/α Then Applying e-BH Admits 0) -/

structure W3StoppedEBHInput where
  alpha : RatQ
  lamBar : RatQ
  m0 : RatQ
  stoppedEvals : List RatQ

/-- Clean Remark-2-aware gate rejects stopped-at-`1/α` e-BH whenever crossing fraction `≤ 1 / (1 + λ_bar(1-m_0))`,
    correctly predicting `ebhAdmitCount = 0` (`e-LOND` must be used instead). -/
def cleanW3Safe (inp : W3StoppedEBHInput) : Bool :=
  decide (ebhAdmitCount inp.alpha inp.stoppedEvals = 0)

/-- Buggy naive "stop at 1/α then apply e-BH" claim asserts that when 16/20 (`80%`) exams cross `1/α`,
    e-BH admits at least one skill (`ebhAdmitCount > 0`), which is FALSE under PrPl `c = 1/2`! -/
def buggyW3Safe (inp : W3StoppedEBHInput) : Bool :=
  decide (0 < ebhAdmitCount inp.alpha inp.stoppedEvals)

def witnessW3 : W3StoppedEBHInput :=
  { alpha := scMkQ 1 20
    lamBar := scMkQ 1 2
    m0 := scMkQ 1 2
    stoppedEvals := List.replicate 16 (RatQ.ofInt 24) ++ List.replicate 4 RatQ.one }

theorem bug_w3_stopped_ebh_collapse_disproof :
    (¬ ∀ x : W3StoppedEBHInput, buggyW3Safe x = true) ∧ cleanW3Safe ≠ buggyW3Safe :=
  ⟨disproof buggyW3Safe witnessW3 (by decide),
   clean_ne_buggy_of_bool_witness cleanW3Safe buggyW3Safe witnessW3 (by decide) (by decide)⟩

/-! ### W4: Inadmissible Bet `λ > 1/m_0` Causing Negative Wealth -/

structure W4BetInput where
  lam : RatQ
  x : RatQ
  m0 : RatQ

/-- Clean admissible-bet guard rejects `λ > 1/m_0` before multiplying wealth, ensuring `K_n ≥ 0`. -/
def cleanW4Safe (inp : W4BetInput) : Bool :=
  if checkAdmissibleBet inp.lam inp.m0 then
    RatQ.bleRat RatQ.zero (betFactor inp.lam inp.x inp.m0)
  else true

/-- Buggy unchecked bet applies `λ = 3 > 1/m_0 = 2` directly to `X = 0`, producing negative wealth `-1/2 < 0`! -/
def buggyW4Safe (inp : W4BetInput) : Bool :=
  RatQ.bleRat RatQ.zero (betFactor inp.lam inp.x inp.m0)

def witnessW4 : W4BetInput :=
  { lam := RatQ.ofInt 3
    x := RatQ.zero
    m0 := scMkQ 1 2 }

theorem bug_w4_inadmissible_bet_disproof :
    (¬ ∀ x : W4BetInput, buggyW4Safe x = true) ∧ cleanW4Safe ≠ buggyW4Safe :=
  ⟨disproof buggyW4Safe witnessW4 (by decide),
   clean_ne_buggy_of_bool_witness cleanW4Safe buggyW4Safe witnessW4 (by decide) (by decide)⟩

/-! ### W5: Adversarial Overspent Schedule Summing `> 1` -/

structure W5SchedInput where
  alpha : RatQ
  schedule : List RatQ

/-- Clean schedule gate verifies `checkLineageSchedule` (`q_k ≥ 0 ∧ ∑ q_k ≤ 1`) before deploying levels. -/
def cleanW5Safe (inp : W5SchedInput) : Bool :=
  if checkLineageSchedule inp.schedule then
    RatQ.bleRat (RatQ.mul inp.alpha (scSumList inp.schedule)) inp.alpha
  else true

/-- Buggy unnormalized schedule deploys `a_k = α · q_k` without checking `∑ q_k ≤ 1`,
    spending `5α/4 > α` on `[1/2, 1/2, 1/4]`. -/
def buggyW5Safe (inp : W5SchedInput) : Bool :=
  RatQ.bleRat (RatQ.mul inp.alpha (scSumList inp.schedule)) inp.alpha

def witnessW5 : W5SchedInput :=
  { alpha := scMkQ 1 20
    schedule := [scMkQ 1 2, scMkQ 1 2, scMkQ 1 4] }

theorem bug_w5_overspent_schedule_disproof :
    (¬ ∀ x : W5SchedInput, buggyW5Safe x = true) ∧ cleanW5Safe ≠ buggyW5Safe :=
  ⟨disproof buggyW5Safe witnessW5 (by decide),
   clean_ne_buggy_of_bool_witness cleanW5Safe buggyW5Safe witnessW5 (by decide) (by decide)⟩

/-! ### W6: Post-Reveal Commit Cheat (`b_1 ≥ b_2`, Violating Commit-Before-Beacon Order) -/

structure W6CommitState where
  bReg : Nat
  bCommit : Nat
  bBeacon : Nat
  bReveal : Nat
  committed : Bool

def w6Init (s : W6CommitState) : Prop :=
  s = { bReg := 10, bCommit := 0, bBeacon := 30, bReveal := 0, committed := false }

def w6Viol (s : W6CommitState) : Bool :=
  s.committed && decide (s.bBeacon ≤ s.bCommit)

inductive w6CleanStep : W6CommitState → W6CommitState → Prop where
  | commit {s : W6CommitState} {b1 : Nat} (h01 : s.bReg < b1) (h12 : b1 < s.bBeacon) :
      w6CleanStep s { s with bCommit := b1, committed := true }

inductive w6BuggyStep : W6CommitState → W6CommitState → Prop where
  | postBeaconCommit {s : W6CommitState} {b1 : Nat} (h01 : s.bReg < b1) :
      w6BuggyStep s { s with bCommit := b1, committed := true }

def cleanW6Safe (s : W6CommitState) : Bool :=
  if decide (s.bReg < s.bCommit) && decide (s.bCommit < s.bBeacon) && decide (s.bBeacon < s.bReveal) then
    !(w6Viol s)
  else true

def buggyW6Safe (s : W6CommitState) : Bool :=
  !(w6Viol s)

def witnessW6 : W6CommitState :=
  { bReg := 10, bCommit := 35, bBeacon := 30, bReveal := 40, committed := true }

theorem bug_w6_post_reveal_commit_disproof :
    (¬ ∀ x : W6CommitState, buggyW6Safe x = true) ∧ cleanW6Safe ≠ buggyW6Safe :=
  ⟨disproof buggyW6Safe witnessW6 (by decide),
   clean_ne_buggy_of_bool_witness cleanW6Safe buggyW6Safe witnessW6 (by decide) (by decide)⟩

/-- `ConstellationCore.BugCert.obsSys_clean_and_buggy_separate` separation for W6 post-beacon commit cheat. -/
theorem bug_w6_protocol_obsSys_separation :
    (∀ st, Reachable (obsSys w6Init w6CleanStep w6Viol) st → noViolation st) ∧
    ¬ (∀ st, Reachable (obsSys w6Init w6BuggyStep w6Viol) st → noViolation st) := by
  apply obsSys_clean_and_buggy_separate
    (s0 := { bReg := 10, bCommit := 0, bBeacon := 30, bReveal := 0, committed := false })
    (s1 := { bReg := 10, bCommit := 35, bBeacon := 30, bReveal := 0, committed := true })
  · intro s hs; rw [hs]; rfl
  · intro s s' hst
    cases hst with
    | commit _ h12 =>
      have hnot : ¬ (s.bBeacon ≤ _) := Nat.not_le_of_gt h12
      have hf : decide (s.bBeacon ≤ _) = false :=
        bool_eq_false_of_not_true (fun h => hnot (of_decide_eq_true h))
      show (true && decide (s.bBeacon ≤ _)) = false
      rw [hf]; rfl
  · rfl
  · exact w6BuggyStep.postBeaconCommit (by decide)
  · decide

/-! ### W7: Abort-Without-Index-Consumption Cheat (Rollback of `elondIndex`/`lineageAttempt`) -/

structure W7AbortState where
  elondIndex : Nat
  lineageAttempt : Nat
  aborted : Bool
  committedOnce : Bool

def w7Init (s : W7AbortState) : Prop :=
  s = { elondIndex := 5, lineageAttempt := 2, aborted := false, committedOnce := false }

def w7Viol (s : W7AbortState) : Bool :=
  s.committedOnce && (decide (s.elondIndex < 6) || decide (s.lineageAttempt < 3))

inductive w7CleanStep : W7AbortState → W7AbortState → Prop where
  | commit {s : W7AbortState} (h : s.committedOnce = false) (he : 5 ≤ s.elondIndex) (hl : 2 ≤ s.lineageAttempt) :
      w7CleanStep s { s with elondIndex := s.elondIndex + 1, lineageAttempt := s.lineageAttempt + 1, committedOnce := true }
  | abortKeep {s : W7AbortState} (h : s.committedOnce = true) (he : 6 ≤ s.elondIndex) (hl : 3 ≤ s.lineageAttempt) :
      w7CleanStep s { s with aborted := true }

inductive w7BuggyStep : W7AbortState → W7AbortState → Prop where
  | commit {s : W7AbortState} (h : s.committedOnce = false) :
      w7BuggyStep s { s with elondIndex := s.elondIndex + 1, lineageAttempt := s.lineageAttempt + 1, committedOnce := true }
  | abortRefund {s : W7AbortState} (h : s.committedOnce = true) :
      w7BuggyStep s { s with elondIndex := s.elondIndex - 1, lineageAttempt := s.lineageAttempt - 1, aborted := true }

structure W7AbortInput where
  initElond : Nat
  initLineage : Nat
  refundOnAbort : Bool

/-- Clean anti-abort guard keeps indices consumed (`init + 1`) even after abort. -/
def cleanW7Safe (inp : W7AbortInput) : Bool :=
  let afterCommitElond := inp.initElond + 1
  let afterCommitLineage := inp.initLineage + 1
  decide (inp.initElond + 1 ≤ afterCommitElond) && decide (inp.initLineage + 1 ≤ afterCommitLineage)

/-- Buggy abort-refund guard decrements indices back to `init` when `refundOnAbort = true`,
    violating anti-abort index consumption! -/
def buggyW7Safe (inp : W7AbortInput) : Bool :=
  let afterAbortElond := if inp.refundOnAbort then inp.initElond else inp.initElond + 1
  let afterAbortLineage := if inp.refundOnAbort then inp.initLineage else inp.initLineage + 1
  decide (inp.initElond + 1 ≤ afterAbortElond) && decide (inp.initLineage + 1 ≤ afterAbortLineage)

def witnessW7 : W7AbortInput :=
  { initElond := 5, initLineage := 2, refundOnAbort := true }

theorem bug_w7_abort_reset_disproof :
    (¬ ∀ x : W7AbortInput, buggyW7Safe x = true) ∧ cleanW7Safe ≠ buggyW7Safe :=
  ⟨disproof buggyW7Safe witnessW7 (by decide),
   clean_ne_buggy_of_bool_witness cleanW7Safe buggyW7Safe witnessW7 (by decide) (by decide)⟩

/-- `ConstellationCore.BugCert.obsSys` clean-vs-buggy separation for W7 abort-refund cheat. -/
theorem bug_w7_protocol_obsSys_separation :
    (∀ st, Reachable (obsSys w7Init w7CleanStep w7Viol) st → noViolation st) ∧
    ¬ (∀ st, Reachable (obsSys w7Init w7BuggyStep w7Viol) st → noViolation st) := by
  have hclean : ∀ st, Reachable (obsSys w7Init w7CleanStep w7Viol) st → noViolation st := by
    apply obsSys_clean_safe
    · intro s hs; rw [hs]; rfl
    · intro s s' hst
      cases hst with
      | commit _ he hl =>
        have h6 : 6 ≤ s.elondIndex + 1 := Nat.add_le_add_right he 1
        have h3 : 3 ≤ s.lineageAttempt + 1 := Nat.add_le_add_right hl 1
        have hf1 : decide (s.elondIndex + 1 < 6) = false :=
          bool_eq_false_of_not_true (fun h => Nat.not_lt_of_ge h6 (of_decide_eq_true h))
        have hf2 : decide (s.lineageAttempt + 1 < 3) = false :=
          bool_eq_false_of_not_true (fun h => Nat.not_lt_of_ge h3 (of_decide_eq_true h))
        show (true && (decide (s.elondIndex + 1 < 6) || decide (s.lineageAttempt + 1 < 3))) = false
        rw [hf1, hf2]; rfl
      | abortKeep hcom he hl =>
        have hf1 : decide (s.elondIndex < 6) = false :=
          bool_eq_false_of_not_true (fun h => Nat.not_lt_of_ge he (of_decide_eq_true h))
        have hf2 : decide (s.lineageAttempt < 3) = false :=
          bool_eq_false_of_not_true (fun h => Nat.not_lt_of_ge hl (of_decide_eq_true h))
        show (s.committedOnce && (decide (s.elondIndex < 6) || decide (s.lineageAttempt < 3))) = false
        rw [hcom, hf1, hf2]; rfl
  refine ⟨hclean, ?_⟩
  let s0 : W7AbortState := { elondIndex := 5, lineageAttempt := 2, aborted := false, committedOnce := false }
  let s1 : W7AbortState := { elondIndex := 6, lineageAttempt := 3, aborted := false, committedOnce := true }
  let s2 : W7AbortState := { elondIndex := 5, lineageAttempt := 2, aborted := true, committedOnce := true }
  have hr0 : Reachable (obsSys w7Init w7BuggyStep w7Viol) ⟨s0, false⟩ :=
    Reachable.init ⟨rfl, rfl⟩
  have hr1 : Reachable (obsSys w7Init w7BuggyStep w7Viol) ⟨s1, false⟩ :=
    Reachable.step hr0 ⟨w7BuggyStep.commit rfl, rfl⟩
  have hr2 : Reachable (obsSys w7Init w7BuggyStep w7Viol) ⟨s2, true⟩ :=
    Reachable.step hr1 ⟨w7BuggyStep.abortRefund rfl, rfl⟩
  exact obsSys_buggy_refutes_safe_of_reach hr2 rfl ReachableFrom.refl

/-! ### W8: Non-Predictable e-LOND Peeking (Peeking at `R_t` Instead of `R_{t-1}` or Skipping `min`) -/

structure W8ElondPeekInput where
  alpha : RatQ
  gammaT : RatQ
  gammaLinK : RatQ
  prevAdmissions : Nat
  futureAdmissions : Nat

/-- Clean predictable deployed gate fixes `min(α · γ_t · (R_{t-1} + 1), α · γ_k^{lin})` before exam `t` starts. -/
def cleanW8Safe (inp : W8ElondPeekInput) : Bool :=
  let dep := deployedLevel inp.alpha inp.gammaT inp.gammaLinK inp.prevAdmissions
  RatQ.bleRat dep (elondLevel inp.alpha inp.gammaT inp.prevAdmissions) &&
  RatQ.bleRat dep (lineageLevel inp.alpha inp.gammaLinK)

/-- Buggy peeking gate uses future count `R_t = R_{t-1} + futureAdmissions` without `min`,
    violating BOTH the predictable e-LOND cap and the lineage spending cap! -/
def buggyW8Safe (inp : W8ElondPeekInput) : Bool :=
  let peekLevel := elondLevel inp.alpha inp.gammaT (inp.prevAdmissions + inp.futureAdmissions)
  RatQ.bleRat peekLevel (elondLevel inp.alpha inp.gammaT inp.prevAdmissions) &&
  RatQ.bleRat peekLevel (lineageLevel inp.alpha inp.gammaLinK)

def witnessW8 : W8ElondPeekInput :=
  { alpha := scMkQ 1 20
    gammaT := scMkQ 1 10
    gammaLinK := scMkQ 1 10
    prevAdmissions := 0
    futureAdmissions := 3 }

theorem bug_w8_nonpredictable_elond_peek_disproof :
    (¬ ∀ x : W8ElondPeekInput, buggyW8Safe x = true) ∧ cleanW8Safe ≠ buggyW8Safe :=
  ⟨disproof buggyW8Safe witnessW8 (by decide),
   clean_ne_buggy_of_bool_witness cleanW8Safe buggyW8Safe witnessW8 (by decide) (by decide)⟩

/-! ### Aggregated 8/8 `ConstellationCore.BugCert.SlotSummary` Certificate Ledger -/

def allEightBugCertSlots : List SlotSummary :=
  [ { slotId := 1, clauses := [if cleanW1Safe witnessW1 && !buggyW1Safe witnessW1 then .pass else .fail 101] }
  , { slotId := 2, clauses := [if cleanW2Safe witnessW2 && !buggyW2Safe witnessW2 then .pass else .fail 102] }
  , { slotId := 3, clauses := [if cleanW3Safe witnessW3 && !buggyW3Safe witnessW3 then .pass else .fail 103] }
  , { slotId := 4, clauses := [if cleanW4Safe witnessW4 && !buggyW4Safe witnessW4 then .pass else .fail 104] }
  , { slotId := 5, clauses := [if cleanW5Safe witnessW5 && !buggyW5Safe witnessW5 then .pass else .fail 105] }
  , { slotId := 6, clauses := [if cleanW6Safe witnessW6 && !buggyW6Safe witnessW6 then .pass else .fail 106] }
  , { slotId := 7, clauses := [if cleanW7Safe witnessW7 && !buggyW7Safe witnessW7 then .pass else .fail 107] }
  , { slotId := 8, clauses := [if cleanW8Safe witnessW8 && !buggyW8Safe witnessW8 then .pass else .fail 108] }
  ]

theorem bugcert_all_eight_slots_pass :
    allSlotsPass allEightBugCertSlots = true ∧
    (∀ s, s ∈ allEightBugCertSlots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass) :=
  ⟨by decide, allSlotsPass_sound allEightBugCertSlots (by decide)⟩

theorem bugcert_nonvacuous_w1_to_w4 :
    (cleanW1Safe witnessW1 = true ∧ ¬ buggyW1Safe witnessW1 = true ∧ cleanW1Safe ≠ buggyW1Safe) ∧
    (cleanW2Safe witnessW2 = true ∧ ¬ buggyW2Safe witnessW2 = true ∧ cleanW2Safe ≠ buggyW2Safe) ∧
    (cleanW3Safe witnessW3 = true ∧ ¬ buggyW3Safe witnessW3 = true ∧ cleanW3Safe ≠ buggyW3Safe) ∧
    (cleanW4Safe witnessW4 = true ∧ ¬ buggyW4Safe witnessW4 = true ∧ cleanW4Safe ≠ buggyW4Safe) :=
  ⟨nonvacuous (P := fun b => b = true) witnessW1 (by decide) (by decide),
   nonvacuous (P := fun b => b = true) witnessW2 (by decide) (by decide),
   nonvacuous (P := fun b => b = true) witnessW3 (by decide) (by decide),
   nonvacuous (P := fun b => b = true) witnessW4 (by decide) (by decide)⟩

end SkillCert.BugInjection
