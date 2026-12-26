/-
  EmitGoldenVectors — Executable Pure-Init Lean 4.37.0 Golden Vector Emitter (144 Exact Vectors)
  Emits exact rational `[num, den]` pairs, SHA-256 hex digests, and Boolean verdicts using
  `ConstellationCore.WireJson`, `ConstellationCore.RatQ`, `ConstellationCore.RatInterval`,
  `ConstellationCore.CryptoPrim`, and `ConstellationCore.BugCert` for 1:1 bit-exact
  Python `fractions.Fraction` + `hashlib.sha256` differential parity (`0` floating-point drift).
-/
import SkillCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open ConstellationCore.RatInterval
open SkillCert.Core
open SkillCert.Spec
open SkillCert.Proofs.BettingMartingale
open SkillCert.Proofs.StoppedEBH
open SkillCert.Proofs.LineageELond
open SkillCert.Proofs.ResubmissionPrice
open SkillCert.Proofs.CommitReveal
open SkillCert.BugInjection

namespace EmitGolden

def jStr (s : String) : String :=
  "\"" ++ String.ofList (WireJson.escapeJsonChars s.toList) ++ "\""

def jBool (b : Bool) : String :=
  if b then "true" else "false"

def jNat (n : Nat) : String := toString n

def jInt (z : Int) : String := toString z

def jRat (q : RatQ) : String :=
  let r := RatQ.reduce q
  "[" ++ jInt r.num ++ ", " ++ jNat r.den ++ "]"

def jIv (iv : QInterval) : String :=
  "[" ++ jRat iv.lo ++ ", " ++ jRat iv.hi ++ "]"

def jList (xs : List String) : String :=
  "[" ++ String.intercalate ", " xs ++ "]"

def jObj (fields : List (String × String)) : String :=
  "{" ++ String.intercalate ", " (fields.map (fun (k, v) => jStr k ++ ": " ++ v)) ++ "}"

def jRatList (xs : List RatQ) : String :=
  jList (xs.map jRat)

def scJsonNatList (xs : List Nat) : String :=
  jList (xs.map jNat)

def jBoolList (xs : List Bool) : String :=
  jList (xs.map jBool)

def jStepList (xs : List (RatQ × RatQ)) : String :=
  jList (xs.map (fun (l, x) => "[" ++ jRat l ++ ", " ++ jRat x ++ "]"))

/-! ### Category 1: Betting Martingale, Futility & Discrete Ville (28 vectors) -/

def buildBettingVectors : List String :=
  let pairs : List (RatQ × RatQ) :=
    [ (scMkQ (-1) 1, scMkQ 0 1)
    , (scMkQ (-1) 2, scMkQ 0 1)
    , (scMkQ 0 1, scMkQ 0 1)
    , (scMkQ 1 3, scMkQ 0 1)
    , (scMkQ 1 2, scMkQ 0 1)
    , (scMkQ 1 1, scMkQ 0 1)
    , (scMkQ 1 4, scMkQ 1 20)
    , (scMkQ (-1) 4, scMkQ 1 10)
    ]
  let scoreVecs := (List.range pairs.length).zip pairs |>.map (fun (idx, (d, del)) =>
    let x := scoreX d
    let m0 := nullM0 del
    jObj [
      ("id", jStr ("B_score_" ++ toString (idx + 1))),
      ("category", jStr "betting_score_transform"),
      ("d", jRat d), ("delta", jRat del),
      ("x", jRat x), ("m0", jRat m0)
    ])
  let betCases : List (RatQ × RatQ × RatQ × RatQ × RatQ) :=
    -- (lam, x, m0, lamF, mF)
    [ (scMkQ 1 2, scMkQ 1 1, scMkQ 1 2, scMkQ 1 2, scMkQ 21 40)
    , (scMkQ 3 4, scMkQ 1 1, scMkQ 1 2, scMkQ 1 2, scMkQ 21 40)
    , (scMkQ 1 1, scMkQ 0 1, scMkQ 1 2, scMkQ 1 1, scMkQ 21 40)
    , (scMkQ 2 1, scMkQ 0 1, scMkQ 1 2, scMkQ 1 2, scMkQ 1 2)
    , (scMkQ 3 1, scMkQ 0 1, scMkQ 1 2, scMkQ 1 2, scMkQ 1 2) -- inadmissible!
    , (scMkQ 1 2, scMkQ 3 4, scMkQ 21 40, scMkQ 3 4, scMkQ 11 20)
    , (scMkQ 0 1, scMkQ 1 3, scMkQ 1 2, scMkQ 0 1, scMkQ 1 2)
    , (scMkQ (-1) 4, scMkQ 1 2, scMkQ 1 2, scMkQ 1 4, scMkQ 1 2) -- negative lam inadmissible!
    ]
  let factorVecs := (List.range betCases.length).zip betCases |>.map (fun (idx, (lam, x, m0, lamF, mF)) =>
    jObj [
      ("id", jStr ("B_factor_" ++ toString (idx + 1))),
      ("category", jStr "betting_factor"),
      ("lam", jRat lam), ("x", jRat x), ("m0", jRat m0),
      ("lam_f", jRat lamF), ("m_f", jRat mF),
      ("admissible", jBool (checkAdmissibleBet lam m0)),
      ("bet_factor", jRat (betFactor lam x m0)),
      ("futility_factor", jRat (futilityFactor lamF x mF))
    ])
  let pathCases : List (RatQ × RatQ × List (RatQ × RatQ)) :=
    [ (RatQ.one, scMkQ 1 2, [(scMkQ 1 2, RatQ.one), (scMkQ 1 2, RatQ.one), (scMkQ 1 2, RatQ.one)])
    , (RatQ.one, scMkQ 1 2, [(scMkQ 1 2, RatQ.one), (scMkQ 1 2, RatQ.zero), (scMkQ 1 2, scMkQ 1 2)])
    , (RatQ.one, scMkQ 1 2, staleBaselineWitnessPath)
    , (RatQ.one, scMkQ 1 2, List.replicate 5 (RatQ.ofInt 2, scMkQ 1 2))
    , (RatQ.one, scMkQ 21 40, [(scMkQ 1 2, RatQ.one), (scMkQ 3 4, scMkQ 3 4), (scMkQ 1 1, RatQ.zero)])
    , (RatQ.one, scMkQ 1 2, [(scMkQ 3 4, RatQ.one), (scMkQ 3 4, RatQ.one), (scMkQ 3 4, RatQ.one), (scMkQ 3 4, RatQ.one)])
    , (RatQ.one, scMkQ 1 2, [(RatQ.one, RatQ.one), (RatQ.one, RatQ.one), (RatQ.one, RatQ.zero), (RatQ.one, RatQ.one)])
    , (RatQ.one, scMkQ 1 2, [(scMkQ 1 4, scMkQ 1 4), (scMkQ 1 2, scMkQ 3 4)])
    ]
  let pathVecs := (List.range pathCases.length).zip pathCases |>.map (fun (idx, (k0, m0, steps)) =>
    jObj [
      ("id", jStr ("B_path_" ++ toString (idx + 1))),
      ("category", jStr "betting_path"),
      ("k0", jRat k0), ("m0", jRat m0),
      ("steps", jStepList steps),
      ("final_wealth", jRat (wealthPath k0 m0 steps)),
      ("final_futility", jRat (futilityPath k0 m0 steps))
    ])
  -- 4 finite-horizon BettingTree Ville & futility vectors
  let t1 : BettingTree :=
    .step RatQ.one RatQ.one (scMkQ 1 2) [
      (scMkQ 1 2, RatQ.one, .stop (scMkQ 3 2) false false),
      (scMkQ 1 2, RatQ.zero, .stop (scMkQ 1 2) false false)
    ]
  let t2 : BettingTree :=
    .step RatQ.one (RatQ.ofInt 2) (scMkQ 1 2) [
      (scMkQ 1 2, RatQ.one,
        .step (RatQ.ofInt 2) (RatQ.ofInt 2) (scMkQ 1 2) [
          (scMkQ 1 2, RatQ.one, .stop (RatQ.ofInt 4) true false),
          (scMkQ 1 2, RatQ.zero, .stop RatQ.zero false true)
        ]),
      (scMkQ 1 2, RatQ.zero, .stop RatQ.zero false true)
    ]
  let t3 : BettingTree :=
    .step RatQ.one (scMkQ 1 2) (scMkQ 1 2) [
      (scMkQ 1 4, RatQ.one, .stop (scMkQ 5 4) true false),
      (scMkQ 1 2, scMkQ 1 2, .stop RatQ.one false false),
      (scMkQ 1 4, RatQ.zero, .stop (scMkQ 3 4) false true)
    ]
  let t4 : BettingTree := applyFutilityMask (fun w => RatQ.bleRat w (RatQ.ofInt 4)) t2
  let treeCases : List (String × RatQ × BettingTree) :=
    [ ("B_tree_1", scMkQ 1 2, t1)
    , ("B_tree_2", scMkQ 1 4, t2)
    , ("B_tree_3", scMkQ 4 5, t3)
    , ("B_tree_4", scMkQ 1 4, t4)
    ]
  let treeVecs := treeCases.map (fun (vid, alpha, tr) =>
    jObj [
      ("id", jStr vid),
      ("category", jStr "betting_tree_ville"),
      ("alpha", jRat alpha),
      ("root_wealth", jRat tr.rootWealth),
      ("exp_wealth", jRat (treeExpWealth tr)),
      ("admit_prob", jRat (treeAdmitProb tr)),
      ("ville_holds", jBool (RatQ.bleRat (treeAdmitProb tr) alpha))
    ])
  scoreVecs ++ factorVecs ++ pathVecs ++ treeVecs

/-! ### Category 2: Stopped e-BH Collapse (Remark 2, 24 vectors) -/

def buildStoppedEBHVectors : List String :=
  let threshCases : List (Nat × Nat × RatQ × RatQ) :=
    -- (m, k, lamBar, m0)
    [ (20, 16, scMkQ 1 2, scMkQ 1 2)
    , (20, 17, scMkQ 1 2, scMkQ 1 2)
    , (11, 8, scMkQ 3 4, scMkQ 1 2)
    , (11, 9, scMkQ 3 4, scMkQ 1 2)
    , (100, 72, scMkQ 3 4, scMkQ 1 2)
    , (100, 73, scMkQ 3 4, scMkQ 1 2)
    , (30, 20, RatQ.one, scMkQ 1 2)
    , (30, 21, RatQ.one, scMkQ 1 2)
    , (20, 10, RatQ.ofInt 2, scMkQ 1 2)
    , (20, 11, RatQ.ofInt 2, scMkQ 1 2)
    , (20, 15, scMkQ 1 2, scMkQ 21 40)
    , (20, 17, scMkQ 1 2, scMkQ 21 40)
    , (40, 22, scMkQ 40 21, scMkQ 21 40)
    , (40, 21, scMkQ 40 21, scMkQ 21 40)
    ]
  let threshVecs := (List.range threshCases.length).zip threshCases |>.map (fun (idx, (m, k, lb, m0)) =>
    jObj [
      ("id", jStr ("E_thresh_" ++ toString (idx + 1))),
      ("category", jStr "stopped_ebh_threshold"),
      ("m", jNat m), ("k", jNat k),
      ("lam_bar", jRat lb), ("m0", jRat m0),
      ("overshoot_factor", jRat (stoppedOvershootFactor lb m0)),
      ("feasible", jBool (checkStoppedEBHFeasible m k lb m0))
    ])
  let ebhLists : List (RatQ × List RatQ) :=
    [ (scMkQ 1 20, List.replicate 16 (RatQ.ofInt 24) ++ List.replicate 4 RatQ.one)
    , (scMkQ 1 20, List.replicate 17 (RatQ.ofInt 24) ++ List.replicate 3 RatQ.one)
    , (scMkQ 1 20, List.replicate 8 (RatQ.ofInt 27) ++ List.replicate 3 RatQ.one)
    , (scMkQ 1 20, List.replicate 9 (RatQ.ofInt 27) ++ List.replicate 2 RatQ.one)
    , (scMkQ 1 20, List.replicate 10 (RatQ.ofInt 29) ++ List.replicate 5 RatQ.one)
    , (scMkQ 1 20, List.replicate 11 (RatQ.ofInt 29) ++ List.replicate 4 RatQ.one)
    , (scMkQ 1 20, List.replicate 10 (RatQ.ofInt 39) ++ List.replicate 10 RatQ.one)
    , (scMkQ 1 20, List.replicate 11 (RatQ.ofInt 39) ++ List.replicate 9 RatQ.one)
    , (scMkQ 1 10, [RatQ.ofInt 100, RatQ.ofInt 25, RatQ.ofInt 12, RatQ.one, RatQ.one])
    , (scMkQ 1 20, [RatQ.ofInt 400, RatQ.ofInt 200, RatQ.ofInt 5, RatQ.one])
    ]
  let ebhVecs := (List.range ebhLists.length).zip ebhLists |>.map (fun (idx, (alpha, es)) =>
    jObj [
      ("id", jStr ("E_admit_" ++ toString (idx + 1))),
      ("category", jStr "stopped_ebh_admit"),
      ("alpha", jRat alpha),
      ("evalues", jRatList es),
      ("admit_count", jNat (ebhAdmitCount alpha es))
    ])
  threshVecs ++ ebhVecs

/-! ### Category 3: Lineage α-Spending & Online e-LOND (28 vectors) -/

def buildLineageELondVectors : List String :=
  let elondCases : List (RatQ × RatQ × RatQ × Nat) :=
    -- (alpha, gammaT, gammaLinK, prevAdmissions)
    [ (scMkQ 1 20, scMkQ 1 2, scMkQ 1 2, 0)
    , (scMkQ 1 20, scMkQ 1 4, scMkQ 1 2, 0)
    , (scMkQ 1 20, scMkQ 1 4, scMkQ 1 2, 1)
    , (scMkQ 1 20, scMkQ 1 4, scMkQ 1 2, 3)
    , (scMkQ 1 20, scMkQ 1 10, scMkQ 1 5, 0)
    , (scMkQ 1 20, scMkQ 1 10, scMkQ 1 5, 4)
    , (scMkQ 1 20, scMkQ 1 100, scMkQ 1 20, 0)
    , (scMkQ 1 20, scMkQ 1 100, scMkQ 1 20, 10)
    , (scMkQ 1 10, scMkQ 1 8, scMkQ 1 4, 2)
    , (scMkQ 1 100, scMkQ 1 5, scMkQ 1 10, 5)
    ]
  let elondVecs := (List.range elondCases.length).zip elondCases |>.map (fun (idx, (alpha, gt, gl, rPrev)) =>
    jObj [
      ("id", jStr ("L_elond_" ++ toString (idx + 1))),
      ("category", jStr "lineage_elond_level"),
      ("alpha", jRat alpha), ("gamma_t", jRat gt), ("gamma_lin", jRat gl),
      ("prev_admissions", jNat rPrev),
      ("elond_level", jRat (elondLevel alpha gt rPrev)),
      ("lineage_level", jRat (lineageLevel alpha gl)),
      ("deployed_level", jRat (deployedLevel alpha gt gl rPrev))
    ])
  let resubCases : List (RatQ × Nat) :=
    [ (scMkQ 27 1000, 1)
    , (scMkQ 27 1000, 5)
    , (scMkQ 27 1000, 10)
    , (scMkQ 27 1000, 20)
    , (scMkQ 1 20, 1)
    , (scMkQ 1 20, 5)
    , (scMkQ 1 20, 10)
    , (scMkQ 1 20, 20)
    ]
  let resubVecs := (List.range resubCases.length).zip resubCases |>.map (fun (idx, (sig, k)) =>
    jObj [
      ("id", jStr ("L_resub_" ++ toString (idx + 1))),
      ("category", jStr "lineage_resub_blowup"),
      ("sigma", jRat sig), ("retries", jNat k),
      ("fail_prob", jRat (constResubFailProb sig k))
    ])
  let schedCases : List (List RatQ) :=
    [ [scMkQ 1 2, scMkQ 1 4, scMkQ 1 4]
    , [scMkQ 1 3, scMkQ 1 3, scMkQ 1 3]
    , [scMkQ 1 2, scMkQ 1 2, scMkQ 1 4] -- invalid (> 1)
    , [scMkQ 1 2, scMkQ (-1) 4, scMkQ 1 2] -- invalid (< 0)
    , List.replicate 5 (scMkQ 1 5)
    , [scMkQ 6 11, scMkQ 3 11, scMkQ 2 11]
    ]
  let schedVecs := (List.range schedCases.length).zip schedCases |>.map (fun (idx, qs) =>
    jObj [
      ("id", jStr ("L_sched_" ++ toString (idx + 1))),
      ("category", jStr "lineage_schedule"),
      ("schedule", jRatList qs),
      ("sum", jRat (scSumList qs)),
      ("valid", jBool (checkLineageSchedule qs))
    ])
  let predCases : List (RatQ × RatQ × Nat × List Bool × List Bool) :=
    [ (scMkQ 1 20, scMkQ 1 4, 3, [true, false, true], [true, true])
    , (scMkQ 1 20, scMkQ 1 4, 3, [true, false, true], [false, false])
    , (scMkQ 1 20, scMkQ 1 10, 0, [], [true, true, true])
    , (scMkQ 1 10, scMkQ 1 5, 4, [false, false, true, true], [true])
    ]
  let predVecs := (List.range predCases.length).zip predCases |>.map (fun (idx, (alpha, gt, tPrev, pref, fut)) =>
    let full := pref ++ fut
    jObj [
      ("id", jStr ("L_pred_" ++ toString (idx + 1))),
      ("category", jStr "elond_predictable"),
      ("alpha", jRat alpha), ("gamma_t", jRat gt), ("t_prev", jNat tPrev),
      ("history", jBoolList full),
      ("level", jRat (predictableElondLevel alpha gt tPrev full))
    ])
  elondVecs ++ resubVecs ++ schedVecs ++ predVecs

/-! ### Category 4: Price of Resubmission-Proofness, Minimax/Learned Schedules & Grid (36 vectors) -/

def buildResubmissionPriceVectors : List String :=
  let logInputs : List (Int × Nat) :=
    [(1, 4), (1, 2), (3, 4), (1, 1), (3, 2), (2, 1), (5, 2), (4, 1), (10, 1), (20, 1)]
  let logVecs := (List.range logInputs.length).zip logInputs |>.map (fun (idx, (n, d)) =>
    if hd : 0 < d then
      let u := RatQ.mkQ n d hd
      if hu : RatQ.lt RatQ.zero u then
        let iv := ratLogQInterval u hu
        let padeLo := if hge : RatQ.le RatQ.one u then (ratLogPadeGeOne u hge).lo else iv.lo
        jObj [
          ("id", jStr ("P_log_" ++ toString (idx + 1))),
          ("category", jStr "rat_log_interval"),
          ("u", jRat u),
          ("interval", jIv iv),
          ("width", jRat (RatInterval.width iv)),
          ("pade_lo", jRat padeLo)
        ]
      else "{}"
    else "{}")
  -- 6 Gibbs / KL tangent interval vectors
  let klPairs : List (List RatQ × List RatQ) :=
    [ ([scMkQ 1 2, scMkQ 1 2], [scMkQ 1 2, scMkQ 1 2])
    , ([scMkQ 3 4, scMkQ 1 4], [scMkQ 1 2, scMkQ 1 2])
    , ([scMkQ 1 2, scMkQ 1 4, scMkQ 1 4], [scMkQ 1 3, scMkQ 1 3, scMkQ 1 3])
    , ([scMkQ 1 2, scMkQ 1 4, scMkQ 1 4], [scMkQ 6 11, scMkQ 3 11, scMkQ 2 11])
    , ([scMkQ 3 5, scMkQ 2 5], [scMkQ 2 5, scMkQ 2 5]) -- sub-probability q summing to 4/5!
    , ([scMkQ 7 10, scMkQ 2 10, scMkQ 1 10], [scMkQ 1 4, scMkQ 1 4, scMkQ 1 4])
    ]
  let klVecs := (List.range klPairs.length).zip klPairs |>.map (fun (idx, (ps, qs)) =>
    let lo := scSumList ((ps.zip qs).map (fun (p, q) => RatQ.sub p q))
    let hi := scSumList ((ps.zip qs).map (fun (p, q) =>
      if hq : RatQ.lt RatQ.zero q then RatQ.mul p (RatQ.sub (RatQ.divPos p q hq) RatQ.one) else RatQ.zero))
    jObj [
      ("id", jStr ("P_kl_" ++ toString (idx + 1))),
      ("category", jStr "gibbs_kl_bracket"),
      ("pi", jRatList ps), ("q", jRatList qs),
      ("kl_lo", jRat lo), ("kl_hi", jRat hi)
    ])
  -- 6 Harmonic numbers & Prop. 9 harmonic schedule vectors
  let harmNs : List Nat := [1, 2, 3, 4, 5, 8]
  let harmVecs := (List.range harmNs.length).zip harmNs |>.map (fun (idx, n) =>
    if hn : 0 < n then
      let hN := scHarmonic n
      let sched := (List.finRange n).map (harmonicSched n hn)
      jObj [
        ("id", jStr ("P_harm_" ++ toString (idx + 1))),
        ("category", jStr "harmonic_schedule"),
        ("n", jNat n),
        ("harmonic_h", jRat hN),
        ("schedule", jRatList sched),
        ("schedule_sum", jRat (scSumList sched))
      ]
    else "{}")
  -- 6 Theorem 10 learned Laplace-smoothed schedules (including adversarial poisoned counts!)
  let learnedCases : List (RatQ × List Nat) :=
    [ (scMkQ 1 20, [0, 0, 0, 0])
    , (scMkQ 1 20, [10, 5, 3, 2])
    , (scMkQ 1 20, [0, 0, 0, 100]) -- adversarial flood on attempt 4
    , (scMkQ 1 10, [50, 20, 10])
    , (scMkQ 1 5, [1, 1, 1, 1, 1])
    , (scMkQ 1 100, [1000, 0, 0, 0]) -- extreme skew
    ]
  let learnedVecs := (List.range learnedCases.length).zip learnedCases |>.map (fun (idx, (eps, cs)) =>
    if hN : 0 < cs.length then
      let cntFn : Fin cs.length → Nat := fun k => cs[k.val]'k.isLt
      let sched := (List.finRange cs.length).map (learnedSched cs.length hN eps cntFn)
      jObj [
        ("id", jStr ("P_learned_" ++ toString (idx + 1))),
        ("category", jStr "learned_schedule"),
        ("eps", jRat eps),
        ("counts", scJsonNatList cs),
        ("schedule", jRatList sched),
        ("schedule_sum", jRat (scSumList sched))
      ]
    else "{}")
  -- 8 Theorem 11 level-tuned geometric grid & mixture wealth vectors
  let gridCases : List (RatQ × RatQ × Nat) :=
    [ (RatQ.ofInt 3, scMkQ 1 2, 0)
    , (RatQ.ofInt 3, scMkQ 1 2, 1)
    , (RatQ.ofInt 3, scMkQ 1 2, 3)
    , (RatQ.ofInt 5, scMkQ 1 2, 0)
    , (RatQ.ofInt 5, scMkQ 1 2, 2)
    , (RatQ.ofInt 10, scMkQ 21 40, 0)
    , (RatQ.ofInt 10, scMkQ 21 40, 2)
    , (scMkQ 7 2, scMkQ 11 20, 4)
    ]
  let gridVecs := (List.range gridCases.length).zip gridCases |>.map (fun (idx, (L, m0, j)) =>
    if hL : RatQ.lt RatQ.zero L then
      if hm0 : RatQ.lt RatQ.zero m0 then
        let rho := gridRho L hL
        let lam := gridLam L m0 hL hm0 j
        jObj [
          ("id", jStr ("P_grid_" ++ toString (idx + 1))),
          ("category", jStr "level_tuned_grid"),
          ("L", jRat L), ("m0", jRat m0), ("j", jNat j),
          ("rho", jRat rho), ("lam_j", jRat lam),
          ("admissible", jBool (checkAdmissibleBet lam m0)),
          ("floor_1_minus_rho", jRat (RatQ.sub RatQ.one rho))
        ]
      else "{}"
    else "{}")
  logVecs ++ klVecs ++ harmVecs ++ learnedVecs ++ gridVecs

/-! ### Category 5: Commit-Reveal SHA-256 Credentials & 8 BugCert Witnesses (28 vectors) -/

def buildCommitRevealAndBugCertVectors : List String :=
  let hashPayloads : List (String × List Nat) :=
    [ ("C_sha_empty", [])
    , ("C_sha_abc", nistAbcBytes)
    , ("C_sha_skill_v1", [0x73, 0x6b, 0x69, 0x6c, 0x6c, 0x5f, 0x76, 0x31])
    , ("C_sha_commit_1", [0x70, 0x31, 0x72, 0x31, 0x74, 0x31])
    , ("C_sha_seed_1", [0x70, 0x31, 0x62, 0x31])
    , ("C_sha_arm0", [0x61, 0x72, 0x6d, 0x30, 0x3a, 0x31, 0x30])
    , ("C_sha_arm1", [0x61, 0x72, 0x6d, 0x31, 0x3a, 0x32, 0x38])
    , ("C_sha_dual_tag", [0x01, 0x30, 0x02, 0x31, 0x74])
    ]
  let shaVecs := hashPayloads.map (fun (vid, bs) =>
    jObj [
      ("id", jStr vid),
      ("category", jStr "crypto_sha256"),
      ("bytes", scJsonNatList bs),
      ("sha256_hex", jStr (digestToHex (sha256Bytes bs)))
    ])
  -- 12 Algorithm 1 credential accept/reject vectors
  let sk := [0x73, 0x6b]
  let sec := [0x70, 0x31]
  let slt := [0x72, 0x31]
  let th := [0x74, 0x31]
  let bcn := [0x62, 0x31]
  let a0 := [0x30]
  let a1 := [0x31]
  let dSk := sha256Bytes sk
  let dCom := computeCommitDigest sec slt th
  let dSeed := computeSeedDigest sec bcn
  let dA0 := computeArmRoot a0
  let dA1 := computeArmRoot a1
  let credCases : List (String × Nat × Nat × Nat × Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List Nat) :=
    [ ("C_cred_valid_1", 10, 20, 30, 40, sk, sec, slt, th, bcn, a0, a1)
    , ("C_cred_valid_2", 1, 2, 3, 4, sk, sec, slt, th, bcn, a0, a1)
    , ("C_cred_bad_b01_eq", 20, 20, 30, 40, sk, sec, slt, th, bcn, a0, a1)
    , ("C_cred_bad_b12_eq", 10, 30, 30, 40, sk, sec, slt, th, bcn, a0, a1)
    , ("C_cred_bad_b12_post", 10, 35, 30, 40, sk, sec, slt, th, bcn, a0, a1)
    , ("C_cred_bad_b23_early", 10, 20, 30, 25, sk, sec, slt, th, bcn, a0, a1)
    , ("C_cred_tamper_skill", 10, 20, 30, 40, [0x73, 0x6c], sec, slt, th, bcn, a0, a1)
    , ("C_cred_tamper_secret", 10, 20, 30, 40, sk, [0x70, 0x32], slt, th, bcn, a0, a1)
    , ("C_cred_tamper_theta", 10, 20, 30, 40, sk, sec, slt, [0x74, 0x32], bcn, a0, a1)
    , ("C_cred_tamper_beacon", 10, 20, 30, 40, sk, sec, slt, th, [0x62, 0x32], a0, a1)
    , ("C_cred_tamper_arm0", 10, 20, 30, 40, sk, sec, slt, th, bcn, [0x31], a1)
    , ("C_cred_tamper_arm1", 10, 20, 30, 40, sk, sec, slt, th, bcn, a0, [0x30])
    ]
  let credVecs := credCases.map (fun (vid, b0, b1, b2, b3, sk', sec', slt', th', bcn', a0', a1') =>
    let ok := verifyCredentialCheck b0 b1 b2 b3 sk' sec' slt' th' bcn' a0' a1' dSk dCom dSeed dA0 dA1
    jObj [
      ("id", jStr vid),
      ("category", jStr "commit_reveal_verify"),
      ("heights", scJsonNatList [b0, b1, b2, b3]),
      ("skill_bytes", scJsonNatList sk'), ("secret_bytes", scJsonNatList sec'),
      ("salt_bytes", scJsonNatList slt'), ("theta_bytes", scJsonNatList th'),
      ("beacon_bytes", scJsonNatList bcn'), ("arm0_bytes", scJsonNatList a0'), ("arm1_bytes", scJsonNatList a1'),
      ("logged_skill_hex", jStr (digestToHex dSk)),
      ("logged_commit_hex", jStr (digestToHex dCom)),
      ("logged_seed_hex", jStr (digestToHex dSeed)),
      ("logged_arm0_hex", jStr (digestToHex dA0)),
      ("logged_arm1_hex", jStr (digestToHex dA1)),
      ("verified", jBool ok)
    ])
  -- 8 BugCert separation vectors (W1..W8)
  let bugCases : List (String × Nat × Bool × Bool) :=
    [ ("W1_stale_baseline", 1, cleanW1Safe witnessW1, buggyW1Safe witnessW1)
    , ("W2_unspent_resubmission", 2, cleanW2Safe witnessW2, buggyW2Safe witnessW2)
    , ("W3_stopped_ebh_collapse", 3, cleanW3Safe witnessW3, buggyW3Safe witnessW3)
    , ("W4_inadmissible_bet", 4, cleanW4Safe witnessW4, buggyW4Safe witnessW4)
    , ("W5_overspent_schedule", 5, cleanW5Safe witnessW5, buggyW5Safe witnessW5)
    , ("W6_post_reveal_commit", 6, cleanW6Safe witnessW6, buggyW6Safe witnessW6)
    , ("W7_abort_reset_index", 7, cleanW7Safe witnessW7, buggyW7Safe witnessW7)
    , ("W8_nonpredictable_elond_peek", 8, cleanW8Safe witnessW8, buggyW8Safe witnessW8)
    ]
  let bugVecs := bugCases.map (fun (vid, sid, cl, bg) =>
    jObj [
      ("id", jStr vid),
      ("category", jStr "bugcert_separation"),
      ("slot_id", jNat sid),
      ("clean_safe", jBool cl),
      ("buggy_safe", jBool bg),
      ("separated", jBool (cl && !bg))
    ])
  shaVecs ++ credVecs ++ bugVecs

def emitAllJson : String :=
  let vecs :=
    buildBettingVectors ++
    buildStoppedEBHVectors ++
    buildLineageELondVectors ++
    buildResubmissionPriceVectors ++
    buildCommitRevealAndBugCertVectors
  "{\n" ++
  "  \"schema_version\": \"skillcert.golden_vectors.v1\",\n" ++
  "  \"paper\": \"arXiv:2611.40028\",\n" ++
  "  \"total_vectors\": " ++ toString vecs.length ++ ",\n" ++
  "  \"all_eight_bugcert_slots_pass\": " ++ jBool (allSlotsPass allEightBugCertSlots) ++ ",\n" ++
  "  \"vectors\": [\n    " ++
  String.intercalate ",\n    " vecs ++
  "\n  ]\n}\n"

end EmitGolden

def main (args : List String) : IO UInt32 := do
  let payload := EmitGolden.emitAllJson
  if args.contains "--stdout" then
    IO.print payload
    return 0
  else
    IO.FS.writeFile "../artifacts/golden_vectors.json" payload
    IO.println "Wrote ../artifacts/golden_vectors.json"
    return 0
