/-
  SkillCert.Spec.ResubmissionPrice — Tier-2 Exact Rational Models for Information-Theoretic
  Price of Resubmission-Proofness (Thm. 7, Prop. 9, Thm. 10, Thm. 11, plus Oresme harmonic
  divergence) via `ConstellationCore.RatInterval`, `ConstellationCore.Protocol`, and an
  abstract `OrderedRealCarrier` (mathematically inhabited by `ℝ` with `Real.log`).
-/
import Vendor.ConstellationCoreSingle
import SkillCert.Spec.SecuritySpec
import SkillCert.Spec.BettingMartingale
import SkillCert.Core

namespace SkillCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open ConstellationCore.RatInterval
open SkillCert.Core

/-! ### Constructive Rational Log Brackets & Satisfiable Abstract Real-Carrier Log Law -/

/-- Exact rational lower tangent `1 - 1/u` for `u > 0` (equals `Protocol.logLowerNonneg (u - 1)` for `u ≥ 1`). -/
def ratLogLo (u : RatQ) (hu : RatQ.lt RatQ.zero u) : RatQ :=
  RatQ.sub RatQ.one (RatQ.divPos RatQ.one u hu)

/-- Exact rational upper tangent `u - 1` for `u > 0`. -/
def ratLogHi (u : RatQ) : RatQ :=
  RatQ.sub u RatQ.one

/-- Constructive proof that `1 - 1/u ≤ u - 1` for every `u > 0` (`(u - 1)^2 / u ≥ 0`). -/
theorem ratLogLo_le_ratLogHi (u : RatQ) (hu : RatQ.lt RatQ.zero u) :
    RatQ.le (ratLogLo u hu) (ratLogHi u) := by
  have hdiff : RatQ.le RatQ.zero (RatQ.mul (RatQ.sub u RatQ.one) (RatQ.sub u RatQ.one)) :=
    RatQ.ratq_sq_nonneg (RatQ.sub u RatQ.one)
  -- Show (u - 1) - (1 - 1/u) ≈ (u - 1)^2 / u by multiplying both sides by u > 0
  have hmul : RatQ.le (RatQ.mul (ratLogLo u hu) u) (RatQ.mul (ratLogHi u) u) := by
    have hL : RatQ.eqv (RatQ.mul (ratLogLo u hu) u) (RatQ.sub u RatQ.one) := by
      have s1 := scSub_mul RatQ.one (RatQ.divPos RatQ.one u hu) u
      have s2 := scEqv_sub_congr (scOne_mul u) (scDivPos_mul_cancel RatQ.one u hu)
      exact RatQ.eqv_trans s1 s2
    have hR : RatQ.eqv (RatQ.sub (RatQ.mul (ratLogHi u) u) (RatQ.sub u RatQ.one))
                       (RatQ.mul (RatQ.sub u RatQ.one) (RatQ.sub u RatQ.one)) := by
      have s1 := scEqv_sub_congr (RatQ.eqv_refl (RatQ.mul (ratLogHi u) u))
                   (RatQ.eqv_symm (scMul_one (RatQ.sub u RatQ.one)))
      exact RatQ.eqv_trans s1 (RatQ.eqv_symm (scMul_sub (RatQ.sub u RatQ.one) u RatQ.one))
    have hge := scLe_of_eqv_right hdiff (RatQ.eqv_symm hR)
    have hle := (scSub_nonneg_iff (RatQ.sub u RatQ.one) (RatQ.mul (ratLogHi u) u)).mp hge
    exact scLe_of_eqv_left hL hle
  -- Cancel positive right factor u > 0 via divPos_le_divPos_right
  have hcancel := scDivPos_le_divPos_right hmul hu
  have hdivL : RatQ.eqv (RatQ.divPos (RatQ.mul (ratLogLo u hu) u) u hu) (ratLogLo u hu) := by
    apply RatQ.le_antisymm_eqv
    · rw [RatQ.divPos_le_iff _ u _ hu]; exact RatQ.le_refl _
    · rw [RatQ.le_divPos_iff _ u _ hu]; exact RatQ.le_refl _
  have hdivR : RatQ.eqv (RatQ.divPos (RatQ.mul (ratLogHi u) u) u hu) (ratLogHi u) := by
    apply RatQ.le_antisymm_eqv
    · rw [RatQ.divPos_le_iff _ u _ hu]; exact RatQ.le_refl _
    · rw [RatQ.le_divPos_iff _ u _ hu]; exact RatQ.le_refl _
  exact scLe_of_eqv_right (scLe_of_eqv_left (RatQ.eqv_symm hdivL) hcancel) hdivR

/-- Pillar 13 `QInterval` enclosing `log(u)` via exact rational tangents `[1 - 1/u, u - 1]`. -/
def ratLogQInterval (u : RatQ) (hu : RatQ.lt RatQ.zero u) : QInterval :=
  ⟨ratLogLo u hu, ratLogHi u, ratLogLo_le_ratLogHi u hu⟩

/-- Tighter Padé-based `QInterval` `[2(u-1)/(u+1), u-1]` for `u ≥ 1` reusing `Protocol.padeLogNonneg`. -/
def ratLogPadeGeOne (u : RatQ) (hu : RatQ.le RatQ.one u) : QInterval :=
  let x := RatQ.sub u RatQ.one
  have hx : RatQ.le RatQ.zero x := (scSub_nonneg_iff RatQ.one u).mpr hu
  ⟨padeLogNonneg x, x, (log_tangent_sandwich x hx).2⟩

/-- Minimal ordered commutative ring carrier receiving an order-preserving embedding of `RatQ`.
    Mathematically inhabited by `(V := ℝ, ofRatQ := RatQ.toReal)` together with `Real.log` in
    `LogLaw ℝ`, avoiding the irrationality obstruction of a `ℚ`-valued logarithm while keeping
    Pure-`Init` Lean 4.37.0 at zero `Classical.choice` and zero `Quot.sound`. -/
structure OrderedRealCarrier (V : Type) where
  zero : V
  one : V
  add : V → V → V
  neg : V → V
  mul : V → V → V
  le : V → V → Prop
  ofRatQ : RatQ → V
  zero_ne_one : zero ≠ one
  le_refl : ∀ x : V, le x x
  le_trans : ∀ {x y z : V}, le x y → le y z → le x z
  le_antisymm : ∀ {x y : V}, le x y → le y x → x = y
  add_comm : ∀ x y : V, add x y = add y x
  add_assoc : ∀ x y z : V, add (add x y) z = add x (add y z)
  add_zero : ∀ x : V, add x zero = x
  add_neg_cancel : ∀ x : V, add x (neg x) = zero
  mul_comm : ∀ x y : V, mul x y = mul y x
  mul_assoc : ∀ x y z : V, mul (mul x y) z = mul x (mul y z)
  mul_one : ∀ x : V, mul x one = x
  mul_add : ∀ x y z : V, mul x (add y z) = add (mul x y) (mul x z)
  add_le_add : ∀ {a b c d : V}, le a b → le c d → le (add a c) (add b d)
  mul_le_mul_of_nonneg_left : ∀ {a b c : V}, le a b → le zero c → le (mul c a) (mul c b)
  ofRatQ_congr : ∀ {p q : RatQ}, RatQ.eqv p q → ofRatQ p = ofRatQ q
  ofRatQ_zero : ofRatQ RatQ.zero = zero
  ofRatQ_one : ofRatQ RatQ.one = one
  ofRatQ_add : ∀ p q : RatQ, ofRatQ (RatQ.add p q) = add (ofRatQ p) (ofRatQ q)
  ofRatQ_neg : ∀ p : RatQ, ofRatQ (RatQ.neg p) = neg (ofRatQ p)
  ofRatQ_mul : ∀ p q : RatQ, ofRatQ (RatQ.mul p q) = mul (ofRatQ p) (ofRatQ q)
  ofRatQ_le : ∀ {p q : RatQ}, RatQ.le p q → le (ofRatQ p) (ofRatQ q)

/-- Subtraction in an `OrderedRealCarrier V`. -/
def OrderedRealCarrier.sub {V : Type} (C : OrderedRealCarrier V) (x y : V) : V :=
  C.add x (C.neg y)

/-- Finite sum `∑_{i=0}^{n-1} f i` in an `OrderedRealCarrier V`. -/
def sumFinV {V : Type} (C : OrderedRealCarrier V) : {n : Nat} → (Fin n → V) → V
  | 0, _ => C.zero
  | k + 1, f => C.add (sumFinV C (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨k, Nat.lt_succ_self k⟩)

/-- Satisfiable tangent-sound logarithm law landing in an abstract `OrderedRealCarrier V`
    (mathematically inhabited by `(V := ℝ, fn := Real.log)`, with zero `ℚ`-irrationality conflict). -/
structure LogLaw (V : Type) (C : OrderedRealCarrier V) where
  fn : (u : RatQ) → RatQ.lt RatQ.zero u → V
  congr : ∀ {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b),
    RatQ.eqv a b → fn a ha = fn b hb
  tangent_lo : ∀ (u : RatQ) (hu : RatQ.lt RatQ.zero u), C.le (C.ofRatQ (ratLogLo u hu)) (fn u hu)
  tangent_hi : ∀ (u : RatQ) (hu : RatQ.lt RatQ.zero u), C.le (fn u hu) (C.ofRatQ (ratLogHi u))
  mul_add : ∀ (a b : RatQ) (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b),
    fn (RatQ.mul a b) (scMul_pos ha hb) = C.add (fn a ha) (fn b hb)
  inv_neg : ∀ (u : RatQ) (hu : RatQ.lt RatQ.zero u),
    fn (RatQ.divPos RatQ.one u hu) (scDivPos_pos (by decide) hu) = C.neg (fn u hu)
  mono : ∀ {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b),
    RatQ.le a b → C.le (fn a ha) (fn b hb)

/-- Exact finite-distribution Shannon entropy `H(π) = ∑ π_k · log(1/π_k)` in `OrderedRealCarrier V`. -/
def entropyLog {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C) (pi : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) : V :=
  sumFinV C (fun i =>
    C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos RatQ.one (pi i) (hpi i)) (scDivPos_pos (by decide) (hpi i))))

/-- Exact finite-distribution cross-entropy `H(π, q) = ∑ π_k · log(1/q_k)` in `OrderedRealCarrier V`. -/
def crossEntropyLog {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C) (pi q : Fin n → RatQ)
    (hq : ∀ i, RatQ.lt RatQ.zero (q i)) : V :=
  sumFinV C (fun i =>
    C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos RatQ.one (q i) (hq i)) (scDivPos_pos (by decide) (hq i))))

/-- Exact finite-distribution KL divergence `KL(π || q) = ∑ π_k · log(π_k / q_k)` in `OrderedRealCarrier V`. -/
def klLog {V : Type} {n : Nat} (C : OrderedRealCarrier V) (L : LogLaw V C) (pi q : Fin n → RatQ)
    (hpi : ∀ i, RatQ.lt RatQ.zero (pi i)) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) : V :=
  sumFinV C (fun i =>
    C.mul (C.ofRatQ (pi i)) (L.fn (RatQ.divPos (pi i) (q i) (hq i)) (scDivPos_pos (hpi i) (hq i))))

/-- Constructive rational lower bound `∑ π_k · (1 - q_k / π_k) = ∑ (π_k - q_k)` for `KL(π || q)`. -/
def klTangentLo {n : Nat} (pi q : Fin n → RatQ) : RatQ :=
  sumFinRatQ (fun i => RatQ.sub (pi i) (q i))

/-- Constructive rational upper bound `∑ π_k · (π_k / q_k - 1)` for `KL(π || q)`. -/
def klTangentHi {n : Nat} (pi q : Fin n → RatQ) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) : RatQ :=
  sumFinRatQ (fun i => RatQ.mul (pi i) (RatQ.sub (RatQ.divPos (pi i) (q i) (hq i)) RatQ.one))

/-- Constructive `QInterval` enclosing `log(1/α) + H(π) + KL(π || q)` up to overshoot `log(1/m_0)` (Thm. 7). -/
def thm7PriceQInterval (lBar logInvM0 : RatQ) (hM0 : RatQ.le RatQ.zero logInvM0) : QInterval :=
  ⟨lBar, RatQ.add lBar logInvM0, by
    have h := RatQ.add_le_add (RatQ.le_refl lBar) hM0
    exact scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero lBar)) h⟩

/-! ### Minimax Schedules (Prop. 9), Learned Laplace Schedule (Thm. 10), Level-Tuned Grid (Thm. 11) -/

/-- Uniform minimax schedule `q_k = 1 / N` on `Fin N` (`N > 0`, Prop. 9(d)). -/
def uniformSched (N : Nat) (hN : 0 < N) (_ : Fin N) : RatQ :=
  RatQ.mkQ 1 N hN

/-- Harmonic minimax schedule `q_k = 1 / ((k + 1) · H_N)` on `Fin N` (`N > 0`, Prop. 9(d)). -/
def harmonicSched (N : Nat) (hN : 0 < N) (k : Fin N) : RatQ :=
  RatQ.divPos (scInvNatSucc k.val) (scHarmonic N) (scHarmonic_pos N hN)

/-- Sum of natural attempt counts `m = ∑_{k=0}^{N-1} c_k`. -/
def countSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | k + 1, c => countSumNat (fun i : Fin k => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + c ⟨k, Nat.lt_succ_self k⟩

/-- Learned Laplace-smoothed schedule `q̂_k = (1 - ε)(c_k + 1)/(m + N) + ε/N` (Thm. 10). -/
def learnedSched (N : Nat) (hN : 0 < N) (eps : RatQ) (counts : Fin N → Nat) (k : Fin N) : RatQ :=
  let m := countSumNat counts
  have hden : 0 < m + N := Nat.add_pos_right m hN
  let laplace := RatQ.mkQ ((counts k + 1 : Nat) : Int) (m + N) hden
  let floor := RatQ.mkQ 1 N hN
  RatQ.add (RatQ.mul (RatQ.sub RatQ.one eps) laplace) (RatQ.mul eps floor)

/-- Level-tuned geometric ratio `ρ = L / (L + 1)` for `L > 0` (Thm. 11). -/
def gridRho (L : RatQ) (hL : RatQ.lt RatQ.zero L) : RatQ :=
  have hL1 : RatQ.lt RatQ.zero (RatQ.add L RatQ.one) := by
    have h1 : RatQ.le RatQ.zero RatQ.one := by decide
    have hadd := RatQ.add_le_add (RatQ.le_refl L) h1
    exact RatQ.lt_of_lt_of_le hL (scLe_of_eqv_left (RatQ.eqv_symm (scAdd_zero L)) hadd)
  RatQ.divPos L (RatQ.add L RatQ.one) hL1

/-- Level-tuned geometric grid bet `λ_j = ρ^{j+1} / m_0` for `j : Nat` (Thm. 11). -/
def gridLam (L m0 : RatQ) (hL : RatQ.lt RatQ.zero L) (hm0 : RatQ.lt RatQ.zero m0) (j : Nat) : RatQ :=
  RatQ.divPos (scPow (gridRho L hL) (j + 1)) m0 hm0

/-- Convex mixture wealth `M_n = ∑_{j=0}^{M-1} w_j · K_n^{(j)}` (Thm. 11). -/
def mixtureWealth {M : Nat} (w wealths : Fin M → RatQ) : RatQ :=
  sumFinRatQ (fun j => RatQ.mul (w j) (wealths j))

end SkillCert.Spec
