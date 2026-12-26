/-
  SkillCert.Proofs.CommitReveal — Pillar 5 Proofs: Commit-Before-Reveal State Machine Safety,
  Monotone Anti-Abort Index Consumption (`ConstellationCore.Protocol.TransSys` + `EpochMono`),
  Algorithm 1 Verifier Soundness & Executable NIST SHA-256 Dual-Arm Binding (`CryptoPrim`).
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Spec.CommitReveal
import SkillCert.Core

namespace SkillCert.Proofs.CommitReveal

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb
open SkillCert.Spec

/-! ### Reachability Safety Invariant & Anti-Rollback Monotonicity (`Protocol.TransSys`) -/

theorem commit_reveal_inv_preserved (b0 t0 k0 r0 : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat) :
    InvPreserved
      (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1)
      (CommitRevealSafetyInv b0 t0 k0 skillBytes secret salt theta beacon arm0 arm1) := by
  constructor
  · intro s hs
    rw [hs]
    refine ⟨rfl, rfl, Nat.le_refl b0, Nat.le_refl t0, Nat.le_refl k0, ?_, ?_, ?_⟩
    · intro hne; exact False.elim (hne rfl)
    · intro hor
      cases hor with
      | inl h => exact ExamPhase.noConfusion h
      | inr h => exact ExamPhase.noConfusion h
    · intro h; exact ExamPhase.noConfusion h
  · intro s s' hinv hstep
    rcases hinv with ⟨hbReg, hskill, hlog, ht, hk, hnonreg, hrev, hver⟩
    cases hstep with
    | commit hph h01 h12 hh =>
      refine ⟨hbReg, hskill, Nat.le_trans hlog hh, Nat.le_succ_of_le ht, Nat.le_succ_of_le hk, ?_, ?_, ?_⟩
      · intro _
        exact ⟨rfl, Nat.add_le_add_right ht 1, Nat.add_le_add_right hk 1, h01, h12, rfl⟩
      · intro hor
        cases hor with
        | inl h => exact ExamPhase.noConfusion h
        | inr h => exact ExamPhase.noConfusion h
      · intro h; exact ExamPhase.noConfusion h
    | reveal hph h23 hopen =>
      have hnr := hnonreg (by rw [hph]; intro h; exact ExamPhase.noConfusion h)
      rcases hnr with ⟨hcons, ht1, hk1, h01, h12, hcd⟩
      refine ⟨hbReg, hskill, ?_, ht, hk, ?_, ?_, ?_⟩
      · rw [← hbReg]
        exact Nat.le_of_lt (Nat.lt_trans h01 (Nat.lt_trans h12 h23))
      · intro _
        exact ⟨hcons, ht1, hk1, h01, h12, hcd⟩
      · intro _
        exact ⟨⟨h01, h12, h23⟩, rfl⟩
      · intro h; exact ExamPhase.noConfusion h
    | verify hph hord hopen hseed =>
      have hnr := hnonreg (by rw [hph]; intro h; exact ExamPhase.noConfusion h)
      have hrv := hrev (Or.inl hph)
      refine ⟨hbReg, hskill, hlog, ht, hk, ?_, ?_, ?_⟩
      · intro _; exact hnr
      · intro _; exact ⟨hord, hrv.2⟩
      · intro _; exact ⟨rfl, rfl⟩
    | abort hph =>
      have hnr : s.indicesConsumed = true ∧ t0 + 1 ≤ s.elondIndex ∧ k0 + 1 ≤ s.lineageAttempt ∧
          s.bReg < s.bCommit ∧ s.bCommit < s.bBeacon ∧
          s.commitDigest = computeCommitDigest secret salt theta := by
        cases hph with
        | inl hc => exact hnonreg (by rw [hc]; intro h; exact ExamPhase.noConfusion h)
        | inr hr => exact hnonreg (by rw [hr]; intro h; exact ExamPhase.noConfusion h)
      refine ⟨hbReg, hskill, hlog, ht, hk, ?_, ?_, ?_⟩
      · intro _; exact hnr
      · intro hor
        cases hor with
        | inl h => exact ExamPhase.noConfusion h
        | inr h => exact ExamPhase.noConfusion h
      · intro h; exact ExamPhase.noConfusion h

theorem commit_reveal_invariant_reachable (b0 t0 k0 r0 : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat) :
    ∀ s : RegistryState,
      Reachable (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1) s →
      CommitRevealSafetyInv b0 t0 k0 skillBytes secret salt theta beacon arm0 arm1 s :=
  inv_holds_all_reachable _ _
    (commit_reveal_inv_preserved b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1)

theorem elond_index_epoch_mono (b0 t0 k0 r0 : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat) :
    EpochMono (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1)
      (fun s => s.elondIndex) := by
  intro s s' hstep
  cases hstep with
  | commit _ _ _ _ => exact Nat.le_succ s.elondIndex
  | reveal _ _ _ => exact Nat.le_refl s.elondIndex
  | verify _ _ _ _ => exact Nat.le_refl s.elondIndex
  | abort _ => exact Nat.le_refl s.elondIndex

theorem elond_index_no_rollback (b0 t0 k0 r0 : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat)
    {s0 s : RegistryState}
    (hr : ReachableFrom (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1) s0 s)
    (hlt : s.elondIndex < s0.elondIndex) : False :=
  epoch_no_rollback _ (fun st => st.elondIndex)
    (elond_index_epoch_mono b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1) hr hlt

theorem lineage_attempt_epoch_mono (b0 t0 k0 r0 : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat) :
    EpochMono (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1)
      (fun s => s.lineageAttempt) := by
  intro s s' hstep
  cases hstep with
  | commit _ _ _ _ => exact Nat.le_succ s.lineageAttempt
  | reveal _ _ _ => exact Nat.le_refl s.lineageAttempt
  | verify _ _ _ _ => exact Nat.le_refl s.lineageAttempt
  | abort _ => exact Nat.le_refl s.lineageAttempt

theorem lineage_attempt_no_rollback (b0 t0 k0 r0 : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat)
    {s0 s : RegistryState}
    (hr : ReachableFrom (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1) s0 s)
    (hlt : s.lineageAttempt < s0.lineageAttempt) : False :=
  epoch_no_rollback _ (fun st => st.lineageAttempt)
    (lineage_attempt_epoch_mono b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1) hr hlt

theorem admitted_count_epoch_mono (b0 t0 k0 r0 : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat) :
    EpochMono (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1)
      (fun s => s.admittedCount) := by
  intro s s' hstep
  cases hstep with
  | commit _ _ _ _ => exact Nat.le_refl s.admittedCount
  | reveal _ _ _ => exact Nat.le_refl s.admittedCount
  | verify _ _ _ _ =>
    rename_i admitted _ _ _ _
    cases admitted with
    | false => exact Nat.le_refl s.admittedCount
    | true => exact Nat.le_succ s.admittedCount
  | abort _ => exact Nat.le_refl s.admittedCount

/-- Anti-abort guarantee: any reachable aborted exam has ALREADY consumed both an e-LOND index
    and a lineage attempt index (`t0 + 1 ≤ elondIndex ∧ k0 + 1 ≤ lineageAttempt`). -/
theorem abort_preserves_consumed_indices (b0 t0 k0 r0 : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat)
    {s : RegistryState}
    (hr : Reachable (registryTransSys b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1) s)
    (habort : s.phase = .aborted) :
    s.indicesConsumed = true ∧ t0 + 1 ≤ s.elondIndex ∧ k0 + 1 ≤ s.lineageAttempt := by
  have hinv := commit_reveal_invariant_reachable b0 t0 k0 r0 skillBytes secret salt theta beacon arm0 arm1 s hr
  have hnr := hinv.2.2.2.2.2.1 (by rw [habort]; intro h; exact ExamPhase.noConfusion h)
  exact ⟨hnr.1, hnr.2.1, hnr.2.2.1⟩

/-! ### Algorithm 1 Credential Verifier Soundness & Executable SHA-256 Witnesses -/

private theorem scDigestEq_sound (a b : Digest256) (h : digestEq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  dsimp only [digestEq] at h
  have h01 := bool_and_left h
  have h7 := bool_and_right h
  have h02 := bool_and_left h01
  have h6 := bool_and_right h01
  have h03 := bool_and_left h02
  have h5 := bool_and_right h02
  have h04 := bool_and_left h03
  have h4 := bool_and_right h03
  have h05 := bool_and_left h04
  have h3 := bool_and_right h04
  have h06 := bool_and_left h05
  have h2 := bool_and_right h05
  have h0 := bool_and_left h06
  have h1 := bool_and_right h06
  rw [Nat.beq_eq.mp h0, Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3,
      Nat.beq_eq.mp h4, Nat.beq_eq.mp h5, Nat.beq_eq.mp h6, Nat.beq_eq.mp h7]

theorem verifyCredentialCheck_sound
    (bReg bCommit bBeacon bReveal : Nat)
    (skillBytes secret salt theta beacon arm0 arm1 : List Nat)
    (loggedSkill loggedCommit loggedSeed loggedArm0 loggedArm1 : Digest256)
    (h : verifyCredentialCheck bReg bCommit bBeacon bReveal
           skillBytes secret salt theta beacon arm0 arm1
           loggedSkill loggedCommit loggedSeed loggedArm0 loggedArm1 = true) :
    CommitRevealOrderSpec bReg bCommit bBeacon bReveal ∧
    sha256Bytes skillBytes = loggedSkill ∧
    computeCommitDigest secret salt theta = loggedCommit ∧
    computeSeedDigest secret beacon = loggedSeed ∧
    computeArmRoot arm0 = loggedArm0 ∧
    computeArmRoot arm1 = loggedArm1 := by
  unfold verifyCredentialCheck at h
  have hA := bool_and_left h
  have hArm1 := bool_and_right h
  have hB := bool_and_left hA
  have hArm0 := bool_and_right hA
  have hC := bool_and_left hB
  have hSeed := bool_and_right hB
  have hD := bool_and_left hC
  have hCom := bool_and_right hC
  have hE := bool_and_left hD
  have hSk := bool_and_right hD
  have hF := bool_and_left hE
  have h23 := bool_and_right hE
  have h01 := bool_and_left hF
  have h12 := bool_and_right hF
  exact ⟨⟨of_decide_eq_true h01, of_decide_eq_true h12, of_decide_eq_true h23⟩,
         scDigestEq_sound _ _ hSk,
         scDigestEq_sound _ _ hCom,
         scDigestEq_sound _ _ hSeed,
         scDigestEq_sound _ _ hArm0,
         scDigestEq_sound _ _ hArm1⟩

/-- Concrete NIST-anchored SHA-256 binding check reusing `ConstellationCore.CryptoPrim.sha256_abc_nist`. -/
theorem commit_reveal_nist_anchor_sound :
    sha256Bytes nistAbcBytes = nistAbcDigest ∧
    sha256Bytes [] = nistEmptyDigest :=
  ⟨sha256_abc_nist, sha256_empty_nist⟩

/-- Concrete dual-arm credential replay witness anchored to NIST FIPS 180-4 SHA-256 vectors:
    valid dual-arm transcripts pass `verifyCredentialCheck`, while altering arm 1 fails immediately! -/
theorem dual_arm_tamper_detected :
    verifyCredentialCheck 10 20 30 40
      nistAbcBytes [0x61] [0x62] [0x63] [] [] nistAbcBytes
      nistAbcDigest nistAbcDigest (sha256Bytes [0x61]) nistEmptyDigest nistAbcDigest = true ∧
    verifyCredentialCheck 10 20 30 40
      nistAbcBytes [0x61] [0x62] [0x63] [] [] []
      nistAbcDigest nistAbcDigest (sha256Bytes [0x61]) nistEmptyDigest nistAbcDigest = false := by
  have hcom : computeCommitDigest [0x61] [0x62] [0x63] = nistAbcDigest := sha256_abc_nist
  have ha0 : computeArmRoot [] = nistEmptyDigest := sha256_empty_nist
  have ha1 : computeArmRoot nistAbcBytes = nistAbcDigest := sha256_abc_nist
  have hseed : digestEq (computeSeedDigest [0x61] []) (sha256Bytes [0x61]) = true := by
    have heq : computeSeedDigest [0x61] [] = sha256Bytes [0x61] := rfl
    rw [heq]
    cases sha256Bytes [0x61] with
    | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
      simp [digestEq, Nat.beq_refl]
  constructor
  · unfold verifyCredentialCheck
    rw [sha256_abc_nist, hcom, ha0, ha1, hseed]
    decide
  · unfold verifyCredentialCheck
    rw [sha256_abc_nist, hcom, ha0, hseed]
    have hneq : digestEq nistEmptyDigest nistAbcDigest = false := by decide
    rw [hneq]
    decide

end SkillCert.Proofs.CommitReveal
