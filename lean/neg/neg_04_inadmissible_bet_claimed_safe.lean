/-
  neg_04_inadmissible_bet_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W4 inadmissible bet `λ = 3 > 1/m_0 = 2` keeps wealth nonnegative on `X = 0`.
-/
import SkillCert

open SkillCert.BugInjection

theorem neg_04_false_inadmissible_bet_safe : buggyW4Safe witnessW4 = true := by
  decide
