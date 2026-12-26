# Anti-Goodhart Dual-TCB Audit (`SkillCert-Frontier`)

`SkillCert-Frontier` enforces a strict **Anti-Goodhart Dual Trusted Computing Base (Dual-TCB)** boundary via `scripts/trust_audit.py` and verifies an exact **`0`-LOC delta** against `rc trust-audit boundary`.

## Policy: Vendored Canon Excluded from Tier-1 Denominator

Vendoring `ConstellationCoreSingle.lean` (`v1.8.0`, `5,169` stripped code LOC) must NEVER inflate the denominator used to judge Tier-1 specification minimalism. `scripts/trust_audit.py` partitions the codebase into **4 project-owned strata** (18 project-owned positive Lean modules + 10 Python modules = 28 project files, excluding `lean/neg/` negative controls) and reports **Stratum 5** (1 verbatim vendored canon module) separately:

| Stratum | Scope | Code LOC | Share of Owned | Share of Full Repo |
| --- | --- | ---: | ---: | ---: |
| **Stratum 1 (Tier-1 Spec)** | `lean/SkillCert/Spec/SecuritySpec.lean` | `39` | **`0.5684%`** | `0.3242%` |
| **Stratum 2 (Tier-2 Models)** | `lean/SkillCert/Spec/{BettingMartingale,StoppedEBH,LineageELond,ResubmissionPrice,CommitReveal}.lean` | `433` | `6.3110%` | `3.5993%` |
| **Stratum 3 (Disjoint Proofs)** | `lean/SkillCert/{Core,Proofs/*,BugInjection/*}.lean`, `SkillCert.lean`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean` | `4,396` | `64.0723%` | `36.5420%` |
| **Stratum 4 (Safe Host Python)** | `python/*.py`, `comparator/*.py`, `scripts/*.py`, `tests/*.py` | `1,993` | `29.0482%` | `16.5669%` |
| **4-Strata Project-Owned Total** | *Excludes `lean/Vendor/` and `lean/neg/`* | **`6,861`** | **`100.0000%`** | `57.0324%` |
| **Stratum 5 (Vendored Canon)** | `lean/Vendor/ConstellationCoreSingle.lean` (`v1.8.0`) | `5,169` | *(excluded)* | `42.9676%` |
| **5-Strata Full-Repo Total** | Lean `10,037` + Python `1,993` (`0`-LOC delta vs `rc trust-audit boundary`) | **`12,030`** | — | **`100.0000%`** |

## Hard-Negative Scanner Self-Tests (`20/20` PASS)

`python -B scripts/trust_audit.py boundary --repo . --self-test --pretty` executes 20 hard-negative self-tests verifying:
1. **Anti-Goodhart Enforcement:** A 600-LOC synthetic vendor file cannot mask a `20%` Tier-1 ratio (`anti_goodhart_vendor_excluded = true`).
2. **Lean Comment/String Lexing & Trust-Hole Rejection:** Catches `sorry`, `sorryAx`, `admit`, `native_decide`, `ofReduceBool`, `axiom`, `unsafe`, `opaque`, `partial`, `@[extern]`, and `@[csimp]` even after `"--"` strings, char quotes, or primed identifiers.
3. **Zero-Exemption Python AST Scanner:** Rejects `eval`/`exec`/`compile`/`__import__` (including bare aliases, `builtins`, and `getattr`), `importlib`, `pickle`, `marshal`, `ctypes`, `os.system`/`popen` aliases, and non-`False` `shell=` subprocess kwargs while allowing benign strings and `re.compile`.

## Reproducibility

```bash
python -B scripts/trust_audit.py boundary --repo . --self-test --pretty
```

---

**Attribution & Non-Affiliation:** Independent personal research by **Jordan D. Endres** (Madison, WI; ORCID `0009-0007-1081-324X`; https://jordanendres.com) with AI assistance from **Gemini 4 Neon (XHigh)**; all proofs and trust-boundary scans were independently machine-verified. Not affiliated with, endorsed by, or sponsored by Sai Praveen Chettupalli, Narahara C. Dingari, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
