/-
  neg_01_stale_baseline_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W1 stale-baseline comparator stays below admission threshold (`32 < 20`).
-/
import SkillCert

open SkillCert.BugInjection

theorem neg_01_false_stale_baseline_safe : buggyW1Safe witnessW1 = true := by
  decide
