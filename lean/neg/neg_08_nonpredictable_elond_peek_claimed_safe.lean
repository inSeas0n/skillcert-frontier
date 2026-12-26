/-
  neg_08_nonpredictable_elond_peek_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W8 non-predictable e-LOND peeking respects the predictable & lineage caps.
-/
import SkillCert

open SkillCert.BugInjection

theorem neg_08_false_elond_peek_safe : buggyW8Safe witnessW8 = true := by
  decide
