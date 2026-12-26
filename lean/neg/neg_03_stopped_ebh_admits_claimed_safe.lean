/-
  neg_03_stopped_ebh_admits_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W3 stopped-at-`1/α` e-BH admits `> 0` skills when 16/20 (`80%`) crossed under PrPl `c = 1/2`.
-/
import SkillCert

open SkillCert.BugInjection

theorem neg_03_false_stopped_ebh_admits : buggyW3Safe witnessW3 = true := by
  decide
