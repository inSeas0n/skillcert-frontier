/-
  neg_07_abort_reset_index_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W7 abort-refund rollback of `elondIndex`/`lineageAttempt` preserves anti-abort safety.
-/
import SkillCert

open SkillCert.BugInjection

theorem neg_07_false_abort_reset_safe : buggyW7Safe witnessW7 = true := by
  decide
