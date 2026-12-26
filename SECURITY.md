# Security Policy

## Scope & Defensive-Only Verification Posture

`SkillCert-Frontier` is a defensive-only formal verification and exact-rational cross-language parity repository certifying anytime-valid, resubmission-proof, and verifiable admission for agent skill registries (`arXiv:2611.40028`) in Pure-`Init` Lean `4.37.0` + `ConstellationCore v1.8.0` paired with a zero-dependency exact `fractions.Fraction` + `hashlib.sha256` Python comparator.

- **Fail-closed admission certification:** Formalized betting supermartingales, Remark 2 stopped e-BH collapse diagnostics, lineage alpha-spending, online e-LOND simultaneous caps, learned Laplace-smoothed schedules, level-tuned geometric grid mixtures, and commit-reveal dual-arm SHA-256 credentials reject stale baselines, un-spent resubmission attacks, stopped e-BH collapses, inadmissible bets, overspent schedules, post-reveal commitments, abort index-rollback cheats, and non-predictable e-LOND peeking.
- **Read-only local telemetry audit:** `scripts/channel1_connectome_audit.py` operates strictly read-only (`?mode=ro` on a disposable snapshot + `PRAGMA query_only = ON`, `0` mutations to external state or SQLite stores, `0 B` GPU) and emits path-redacted receipts with a deterministic offline CI fallback fixture.
- **Zero external network calls:** All proofs, golden parity checks, governance tests, and verification scripts run deterministically offline (`0` network mutations, `0` exploit payloads).

## Reporting a Security or Soundness Issue

For soundness defects, Dual-TCB scanner gaps, or reproducibility bugs in `SkillCert-Frontier` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
