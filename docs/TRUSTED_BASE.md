# Anti-Goodhart Dual-TCB Audit (`SkillCert-Frontier`)

`SkillCert-Frontier` enforces a strict **Anti-Goodhart Dual Trusted Computing Base (Dual-TCB)** boundary via `scripts/trust_audit.py` and verifies an exact **`0`-LOC delta** against `rc trust-audit boundary`.

## Policy: Vendored Canon Excluded from Tier-1 Denominator

Vendoring `ConstellationCoreSingle.lean` (`v1.8.0`, `5,169` stripped code LOC) must NEVER inflate the denominator used to judge Tier-1 specification minimalism. `scripts/trust_audit.py` partitions the codebase into **4 project-owned strata** (excluding `lean/neg/` negative controls) and reports **Stratum 5** (vendored canon) separately:

| Stratum | Scope | Code LOC | Share of Owned | Share of Full Repo |
| --- | --- | ---: | ---: | ---: |
| **Stratum 1 (Tier-1 Spec)** | `lean/SkillCert/Spec/SecuritySpec.lean` | `39` | **`0.6012%`** | `0.3346%` |
| **Stratum 2 (Tier-2 Models)** | `lean/SkillCert/Spec/{BettingMartingale,StoppedEBH,LineageELond,ResubmissionPrice,CommitReveal}.lean` | `400` | `6.1662%` | `3.4317%` |
| **Stratum 3 (Disjoint Proofs)** | `lean/SkillCert/{Core,Proofs/*,BugInjection/*}.lean`, `SkillCert.lean`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean` | `4,078` | `62.8642%` | `34.9863%` |
| **Stratum 4 (Safe Host Python)** | `python/*.py`, `comparator/*.py`, `scripts/*.py`, `tests/*.py` | `1,970` | `30.3684%` | `16.9012%` |
| **4-Strata Project-Owned Total** | *Excludes `lean/Vendor/` and `lean/neg/`* | **`6,487`** | **`100.0000%`** | `55.6537%` |
| **Stratum 5 (Vendored Canon)** | `lean/Vendor/ConstellationCoreSingle.lean` (`v1.8.0`) | `5,169` | *(excluded)* | `44.3463%` |
| **5-Strata Full-Repo Total** | Lean `9,686` + Python `1,970` (`0`-LOC delta vs `rc trust-audit boundary`) | **`11,656`** | — | **`100.0000%`** |

## Hard-Negative Scanner Self-Tests (`20/20` PASS)

`python -B scripts/trust_audit.py boundary --repo . --self-test --pretty` executes 20 hard-negative self-tests verifying:
1. **Anti-Goodhart Enforcement:** A 600-LOC synthetic vendor file cannot mask a `20%` Tier-1 ratio (`anti_goodhart_vendor_excluded = true`).
2. **Lean Comment/String Lexing & Trust-Hole Rejection:** Catches `sorry`, `sorryAx`, `admit`, `native_decide`, `ofReduceBool`, `axiom`, `unsafe`, `opaque`, `partial`, `@[extern]`, and `@[csimp]` even after `"--"` strings, char quotes, or primed identifiers.
3. **Zero-Exemption Python AST Scanner:** Rejects `eval`/`exec`/`compile`/`__import__` (including bare aliases, `builtins`, and `getattr`), `importlib`, `pickle`, `marshal`, `ctypes`, `os.system`/`popen` aliases, and non-`False` `shell=` subprocess kwargs while allowing benign strings and `re.compile`.

## Reproducibility

```bash
python -B scripts/trust_audit.py boundary --repo . --self-test --pretty
```
