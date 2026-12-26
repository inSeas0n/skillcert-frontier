/-
  neg_02_unspent_resubmission_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W2 20 un-spent retries (`1 - 0.973^20 > 0.42`) stay within `α = 0.05`.
-/
import SkillCert

open SkillCert.BugInjection

theorem neg_02_false_unspent_resubmission_safe : buggyW2Safe witnessW2 = true := by
  decide
