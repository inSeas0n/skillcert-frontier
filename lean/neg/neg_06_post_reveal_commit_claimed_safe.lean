/-
  neg_06_post_reveal_commit_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W6 post-beacon commitment (`b_1 = 35 ≥ b_2 = 30`) obeys commit-before-reveal.
-/
import SkillCert

open SkillCert.BugInjection

theorem neg_06_false_post_reveal_commit_safe : buggyW6Safe witnessW6 = true := by
  decide
