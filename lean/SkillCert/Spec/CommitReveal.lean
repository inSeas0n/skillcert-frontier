/-
  SkillCert.Spec.CommitReveal — Tier-2 Deterministic Commit-Reveal Dual-Arm Credential
  State Machine via `ConstellationCore.Protocol.TransSys` and `ConstellationCore.CryptoPrim` (SHA-256).
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Core

namespace SkillCert.Spec

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb

/-- Lifecycle phases of a single committed skill admission exam (Sec. 4.1, 4.4, Alg. 1). -/
inductive ExamPhase where
  | registered : ExamPhase
  | committed : ExamPhase
  | revealed : ExamPhase
  | verified : ExamPhase
  | aborted : ExamPhase
  deriving DecidableEq, Repr

/-- Deterministic registry + exam ledger state binding SHA-256 digests and monotone counters. -/
structure RegistryState where
  logHeight : Nat
  elondIndex : Nat
  lineageAttempt : Nat
  admittedCount : Nat
  phase : ExamPhase
  bReg : Nat
  bCommit : Nat
  bBeacon : Nat
  bReveal : Nat
  skillDigest : Digest256
  commitDigest : Digest256
  seedDigest : Digest256
  arm0Root : Digest256
  arm1Root : Digest256
  indicesConsumed : Bool

/-- Compute SHA-256 commitment `c = H(σ_p || ρ || θ)` via `ConstellationCore.CryptoPrim.sha256Bytes`. -/
def computeCommitDigest (secret salt theta : List Nat) : Digest256 :=
  sha256Bytes (secret ++ salt ++ theta)

/-- Compute SHA-256 hidden-variant seed `σ = H(σ_p || β_{b2})`. -/
def computeSeedDigest (secret beacon : List Nat) : Digest256 :=
  sha256Bytes (secret ++ beacon)

/-- Compute SHA-256 arm transcript root digest via `ConstellationCore.CryptoPrim.sha256Bytes`. -/
def computeArmRoot (armTranscript : List Nat) : Digest256 :=
  sha256Bytes armTranscript

/-- Compute dual-arm credential body digest `χ = H(arm0 || arm1 || commit)` over serialized bytes. -/
def computeDualArmTag (arm0Bytes arm1Bytes commitPayload : List Nat) : Digest256 :=
  sha256Bytes (0x01 :: arm0Bytes ++ (0x02 :: arm1Bytes) ++ commitPayload)

/-- Executable Algorithm 1 credential verifier check (`Sec. 4.4, Appendix G`). -/
def verifyCredentialCheck
    (bReg bCommit bBeacon bReveal : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat)
    (loggedSkill loggedCommit loggedSeed loggedArm0 loggedArm1 : Digest256) : Bool :=
  decide (bReg < bCommit) &&
  decide (bCommit < bBeacon) &&
  decide (bBeacon < bReveal) &&
  digestEq (sha256Bytes skillBytes) loggedSkill &&
  digestEq (computeCommitDigest secret salt theta) loggedCommit &&
  digestEq (computeSeedDigest secret beacon) loggedSeed &&
  digestEq (computeArmRoot arm0) loggedArm0 &&
  digestEq (computeArmRoot arm1) loggedArm1

/-- Initial registered state at log height `b0` with skill digest `H(s)`. -/
def initRegistryState (b0 t0 k0 r0 : Nat) (skillBytes : List Nat) : RegistryState :=
  { logHeight := b0
    elondIndex := t0
    lineageAttempt := k0
    admittedCount := r0
    phase := .registered
    bReg := b0
    bCommit := 0
    bBeacon := 0
    bReveal := 0
    skillDigest := sha256Bytes skillBytes
    commitDigest := sha256IV
    seedDigest := sha256IV
    arm0Root := sha256IV
    arm1Root := sha256IV
    indicesConsumed := false }

/-- Valid deterministic protocol transition relation (Sec. 4.1, 4.3, 4.4):
    - `commit` enforces `bReg < bCommit < bBeacon` AND immediately consumes both `elondIndex` and `lineageAttempt`.
    - `reveal` enforces `bBeacon < bReveal` AND exact SHA-256 commitment binding.
    - `verify` binds both arms' transcript digests and optionally increments `admittedCount`.
    - `abort` ends the exam WITHOUT rolling back `elondIndex`, `lineageAttempt`, or `logHeight`. -/
inductive RegistryStep (skillBytes secret salt theta beacon arm0 arm1 : List Nat) :
    RegistryState → RegistryState → Prop where
  | commit {s : RegistryState} {b1 b2 : Nat}
      (hph : s.phase = .registered)
      (h01 : s.bReg < b1)
      (h12 : b1 < b2)
      (hh : s.logHeight ≤ b1) :
      RegistryStep skillBytes secret salt theta beacon arm0 arm1 s
        { s with
          logHeight := b1
          elondIndex := s.elondIndex + 1
          lineageAttempt := s.lineageAttempt + 1
          phase := .committed
          bCommit := b1
          bBeacon := b2
          commitDigest := computeCommitDigest secret salt theta
          indicesConsumed := true }
  | reveal {s : RegistryState} {b3 : Nat}
      (hph : s.phase = .committed)
      (h23 : s.bBeacon < b3)
      (hopen : digestEq (computeCommitDigest secret salt theta) s.commitDigest = true) :
      RegistryStep skillBytes secret salt theta beacon arm0 arm1 s
        { s with
          logHeight := b3
          phase := .revealed
          bReveal := b3
          seedDigest := computeSeedDigest secret beacon }
  | verify {s : RegistryState} {admitted : Bool}
      (hph : s.phase = .revealed)
      (hord : CommitRevealOrderSpec s.bReg s.bCommit s.bBeacon s.bReveal)
      (hopen : digestEq (computeCommitDigest secret salt theta) s.commitDigest = true)
      (hseed : digestEq (computeSeedDigest secret beacon) s.seedDigest = true) :
      RegistryStep skillBytes secret salt theta beacon arm0 arm1 s
        { s with
          phase := .verified
          admittedCount := if admitted then s.admittedCount + 1 else s.admittedCount
          arm0Root := computeArmRoot arm0
          arm1Root := computeArmRoot arm1 }
  | abort {s : RegistryState}
      (hph : s.phase = .committed ∨ s.phase = .revealed) :
      RegistryStep skillBytes secret salt theta beacon arm0 arm1 s
        { s with phase := .aborted }

/-- `ConstellationCore.Protocol.TransSys` instantiation for the SkillCert commit-reveal protocol. -/
def registryTransSys (b0 t0 k0 r0 : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat) : TransSys RegistryState :=
  { init := fun s => s = initRegistryState b0 t0 k0 r0 skillBytes
    step := RegistryStep skillBytes secret salt theta beacon arm0 arm1 }

/-- Core safety invariant preserved across all reachable states of `registryTransSys`. -/
def CommitRevealSafetyInv (b0 t0 k0 : Nat) (skillBytes secret salt theta beacon arm0 arm1 : List Nat)
    (s : RegistryState) : Prop :=
  s.bReg = b0 ∧
  s.skillDigest = sha256Bytes skillBytes ∧
  b0 ≤ s.logHeight ∧
  t0 ≤ s.elondIndex ∧
  k0 ≤ s.lineageAttempt ∧
  (s.phase ≠ .registered →
    s.indicesConsumed = true ∧
    t0 + 1 ≤ s.elondIndex ∧
    k0 + 1 ≤ s.lineageAttempt ∧
    s.bReg < s.bCommit ∧ s.bCommit < s.bBeacon ∧
    s.commitDigest = computeCommitDigest secret salt theta) ∧
  ((s.phase = .revealed ∨ s.phase = .verified) →
    CommitRevealOrderSpec s.bReg s.bCommit s.bBeacon s.bReveal ∧
    s.seedDigest = computeSeedDigest secret beacon) ∧
  (s.phase = .verified →
    s.arm0Root = computeArmRoot arm0 ∧
    s.arm1Root = computeArmRoot arm1)

end SkillCert.Spec
