/-
  neg_05_overspent_schedule_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W5 overspent schedule `[1/2, 1/2, 1/4]` (`∑ q = 5/4 > 1`) caps total spend at `α`.
-/
import SkillCert

open SkillCert.BugInjection

theorem neg_05_false_overspent_schedule_safe : buggyW5Safe witnessW5 = true := by
  decide
