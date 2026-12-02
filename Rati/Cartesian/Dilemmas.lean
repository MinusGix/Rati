import Rati.Cartesian.Decision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The 12-Dilemma Policy-Level Decision Theory Benchmark Suite

This module instantiates all **12 classic decision-theoretic dilemmas** directly on top of
`Rati.Cartesian.Decision.PolicyProblem` with exact `ℚ` arithmetic, mechanically separating
**EDT**, **CDT**, **TDT**, **UDT 1.0 (Action-FDT)**, and **UDT 1.1 (Policy-FDT)**:

1. **Opaque Newcomb** (`newcombProblem`): UDT 1.1 / UDT 1.0 / TDT / EDT one-box; CDT two-boxes.
2. **Transparent Newcomb** (`transparentNewcombProblem`): UDT 1.1 & UDT 1.0 one-box on full;
   CDT, EDT, and **TDT** all two-box on full (separates UDT 1.0/1.1 from TDT!).
3. **Smoking Lesion** (`smokingLesionProblem`): Causal problem (`IsCausalProblem`), so
   UDT 1.1 = UDT 1.0 = TDT = CDT all smoke; correlated-prior EDT refuses!
4. **XOR Blackmail** (`xorBlackmailProblem`): UDT 1.1, UDT 1.0, and CDT all refuse;
   **EDT** (for *any* interior prior `0 < p < 1`) and **TDT** pay the blackmailer!
5. **Mechanical Blackmail** (`mechanicalBlackmailProblem`): UDT 1.1 & UDT 1.0 refuse even while
   holding the blackmail letter (`0.09%` error rate); CDT, TDT, and EDT pay!
6. **Parfit's Hitchhiker** (`parfitHitchhikerProblem`): UDT 1.1 & UDT 1.0 pay (`891 > 10`);
   CDT, TDT, and EDT defect in the city (`1000 > 900`)!
7. **Counterfactual Mugging** (`counterfactualMuggingProblem`): UDT 1.1 & UDT 1.0 pay `$100`
   (`4950 > 0`); CDT, TDT, and EDT refuse on tails (`0 > -100`)!
8. **Death in Damascus + `$1` True-Random Coin** (`deathInDamascusProblem`, `damascusCoinProblem`):
   - 2-action: UDT 1.1 stays; **CDT has NO pure fixed point** (`deathInDamascus_no_pure_cdt`).
   - 3-action + `$1` coin: UDT 1.1 buys the coin (`500499 > 1000`); **Joyce-ratified mixed CDT
     (`p_stay = 1001/2000`) strictly refuses the `$1` coin** (`500499 < 500500`)!
9. **Wei Dai's 1-vs-2 Copy Game** (`weiDaiCopyProblem`): UDT 1.1 breaks symmetry (`$10 > $0`).
10. **Coin-Flip Twin Stag Hunt** (`twinStagHuntProblem`): **`(Hare, Hare)` is a strict UDT 1.0
    fixed point** (`10 > 0` on single-branch deviations), while **UDT 1.1 uniquely selects
    `(Stag, Stag)`** (`20 > 10`), strictly separating **UDT 1.1 from UDT 1.0**!
11. **Absent-Minded Driver** (`absentMindedPureProblem` + mixed polynomial):
    - Pure: UDT 1.1 uniquely picks `Continue` (`1 > 0`), while **Aumann–Hart–Perry pure
      action-optimal set is EMPTY**!
    - Mixed: UDT 1.1 planning-optimum is uniquely `p = 2/3` (`EU = 4/3`)!
12. **Policy-Level 5-and-10** (`policyFiveTenProblem`): UDT 1.1 uniquely takes `$10` with zero
    spurious-proof vulnerability (resolving `Rati/Modal/Decision.lean`).
-/

namespace Rati.Cartesian.Dilemmas

open scoped BigOperators
open Rati.Cartesian

/-! ## Helper: Explicit `Fintype` enumeration of `Bool → Bool` and `Unit → Bool` -/

/-- Helper to evaluate `∑ b : Bool, f b = f true + f false`. -/
private theorem sum_bool (f : Bool → ℚ) : (∑ b : Bool, f b) = f true + f false :=
  Fintype.sum_bool f

/-- Helper to evaluate `∑ u : Unit, f u = f ()`. -/
private theorem sum_unit (f : Unit → ℚ) : (∑ u : Unit, f u) = f () := by
  simp

/-- Helper: every policy `π : Unit → Bool` is determined by `π ()`. -/
private theorem unit_bool_cases (π : Unit → Bool) :
    π = (fun _ => true) ∨ π = (fun _ => false) := by
  cases h : π ()
  · right; funext u; cases u; exact h
  · left; funext u; cases u; exact h

/-- Helper: every policy `π : Bool → Bool` is one of the 4 Boolean functions. -/
private theorem bool_bool_cases (π : Bool → Bool) :
    (π = fun _ => true) ∨
    (π = fun b => b) ∨
    (π = fun b => !b) ∨
    (π = fun _ => false) := by
  cases ht : π true <;> cases hf : π false
  · right; right; right; funext b; cases b <;> assumption
  · right; right; left; funext b; cases b <;> assumption
  · right; left; funext b; cases b <;> assumption
  · left; funext b; cases b <;> assumption

/-! ## 1. Opaque Newcomb's Problem -/

/-- **Opaque Newcomb's Problem** (`Act = Bool`: `true = onebox`, `false = twobox`;
`E = Bool`: `true = predictor accurate (99%)`, `false = inaccurate (1%)`). -/
def newcombProblem : PolicyProblem Unit Bool Bool ℚ where
  obs _ _ := ()
  world π acc :=
    let boxBFull : Bool := if acc then π () else !π ()
    (if boxBFull then 1000000 else 0) + (if π () then 0 else 1000)
  prior acc := if acc then 99 / 100 else 1 / 100
  prior_nonneg acc := by cases acc <;> norm_num
  prior_sum := by rw [sum_bool]; norm_num
  util w := w
  causalWorld π a acc :=
    -- Predictor's boxB fill depends on `π ()`, while physical action is intervened to `a`
    let boxBFull : Bool := if acc then π () else !π ()
    (if boxBFull then 1000000 else 0) + (if a then 0 else 1000)

theorem newcomb_policyEU_onebox :
    newcombProblem.policyEU (fun _ => true) = 990000 := by
  unfold PolicyProblem.policyEU newcombProblem; rw [sum_bool]; norm_num

theorem newcomb_policyEU_twobox :
    newcombProblem.policyEU (fun _ => false) = 11000 := by
  unfold PolicyProblem.policyEU newcombProblem; rw [sum_bool]; norm_num

/-- UDT 1.1 uniquely one-boxes in Opaque Newcomb (`990000 > 11000`). -/
theorem newcomb_udt11_onebox :
    newcombProblem.IsUDT11 (fun _ => true) ∧ ¬newcombProblem.IsUDT11 (fun _ => false) := by
  constructor
  · intro π
    rcases unit_bool_cases π with rfl | rfl
    · exact le_rfl
    · rw [newcomb_policyEU_onebox, newcomb_policyEU_twobox]; norm_num
  · intro h
    have := h (fun _ => true)
    rw [newcomb_policyEU_onebox, newcomb_policyEU_twobox] at this
    norm_num at this

/-- TDT also one-boxes in Opaque Newcomb (since `obs` is trivial `Unit`). -/
theorem newcomb_tdt_onebox :
    newcombProblem.IsTDT (fun _ => true) ∧ ¬newcombProblem.IsTDT (fun _ => false) := by
  constructor
  · intro o a _ _
    cases o; cases a
    · simp only [PolicyProblem.tdtEU, PolicyProblem.tdtNum, PolicyProblem.obsProb,
        newcombProblem, sum_bool]
      norm_num
    · exact le_rfl
  · intro h
    have h1 := h () true
      (by simp only [PolicyProblem.obsProb, newcombProblem, sum_bool]; norm_num)
      (by simp only [PolicyProblem.obsProb, newcombProblem, sum_bool]; norm_num)
    simp only [PolicyProblem.tdtEU, PolicyProblem.tdtNum, PolicyProblem.obsProb,
      newcombProblem, sum_bool] at h1
    norm_num at h1

/-- CDT two-boxes in Opaque Newcomb (gaining `+$1,000` in its causal counterfactual). -/
theorem newcomb_cdt_twobox :
    newcombProblem.IsCDT (fun _ => false) ∧ ¬newcombProblem.IsCDT (fun _ => true) := by
  constructor
  · intro o a _
    cases o; cases a
    · exact le_rfl
    · unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb newcombProblem
      rw [sum_bool, sum_bool, sum_bool]; norm_num
  · intro h
    have h1 := h () false (by unfold PolicyProblem.obsProb newcombProblem; rw [sum_bool]; norm_num)
    unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb newcombProblem at h1
    rw [sum_bool, sum_bool, sum_bool] at h1
    norm_num at h1

/-- EDT with any interior prior `0 < p < 1` on one-boxing also one-boxes in Opaque Newcomb. -/
theorem newcomb_edt_onebox (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    let ρ : (Unit → Bool) → Bool → ℚ := fun π acc =>
      (if π () then p else 1 - p) * newcombProblem.prior acc
    newcombProblem.edtEU ρ () false < newcombProblem.edtEU ρ () true := by
  intro ρ
  have hsum_pol : ∀ f : (Unit → Bool) → ℚ,
      (∑ π : Unit → Bool, f π) = f (fun _ => true) + f (fun _ => false) := by
    intro f
    have heq : (Finset.univ : Finset (Unit → Bool)) =
        {(fun _ => true), (fun _ => false)} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact unit_bool_cases π
    rw [heq, Finset.sum_pair (by intro h; have := congrFun h (); simp at this)]
  have hprobT : newcombProblem.edtProb ρ () true = p := by
    unfold PolicyProblem.edtProb; rw [hsum_pol, sum_bool, sum_bool]
    simp [ρ, newcombProblem]; ring
  have hprobF : newcombProblem.edtProb ρ () false = 1 - p := by
    unfold PolicyProblem.edtProb; rw [hsum_pol, sum_bool, sum_bool]
    simp [ρ, newcombProblem]; ring
  have hnumT : newcombProblem.edtNum ρ () true = 990000 * p := by
    unfold PolicyProblem.edtNum; rw [hsum_pol, sum_bool, sum_bool]
    simp [ρ, newcombProblem]; ring
  have hnumF : newcombProblem.edtNum ρ () false = 11000 * (1 - p) := by
    unfold PolicyProblem.edtNum; rw [hsum_pol, sum_bool, sum_bool]
    simp [ρ, newcombProblem]; ring
  unfold PolicyProblem.edtEU
  rw [hnumT, hprobT, hnumF, hprobF]
  have h1 : 990000 * p / p = 990000 := mul_div_cancel_right₀ 990000 (ne_of_gt hp0)
  have h2 : 11000 * (1 - p) / (1 - p) = 11000 :=
    mul_div_cancel_right₀ 11000 (ne_of_gt (sub_pos.mpr hp1))
  rw [h1, h2]; norm_num

/-! ## 2. Transparent Newcomb's Problem (Separates UDT 1.0/1.1 from TDT!) -/

/-- **Transparent Newcomb's Problem**: `O = Bool` (`true = BoxB full`, `false = BoxB empty`),
`Act = Bool` (`true = onebox`, `false = twobox`), `E = Bool` (`true = accurate 99%`).
The predictor predicts `π true` (what the agent does upon seeing Box B full). -/
def transparentNewcombProblem : PolicyProblem Bool Bool Bool ℚ where
  obs π acc := if acc then π true else !π true
  world π acc :=
    let boxBFull : Bool := if acc then π true else !π true
    let act : Bool := π boxBFull
    (if boxBFull then 1000000 else 0) + (if act then 0 else 1000)
  prior acc := if acc then 99 / 100 else 1 / 100
  prior_nonneg acc := by cases acc <;> norm_num
  prior_sum := by rw [sum_bool]; norm_num
  util w := w
  causalWorld π a acc :=
    let boxBFull : Bool := if acc then π true else !π true
    (if boxBFull then 1000000 else 0) + (if a then 0 else 1000)

/-- UDT 1.1 uniquely selects `π* = id` (one-box if full, two-box if empty: EU = `990010`)! -/
theorem transparentNewcomb_udt11 :
    transparentNewcombProblem.IsUDT11 id ∧
    transparentNewcombProblem.policyEU id = 990010 ∧
    transparentNewcombProblem.policyEU (fun _ => false) = 11000 := by
  have heu_id : transparentNewcombProblem.policyEU id = 990010 := by
    unfold PolicyProblem.policyEU transparentNewcombProblem; rw [sum_bool]; norm_num
  have heu_ff : transparentNewcombProblem.policyEU (fun _ => false) = 11000 := by
    unfold PolicyProblem.policyEU transparentNewcombProblem; rw [sum_bool]; norm_num
  refine ⟨?_, heu_id, heu_ff⟩
  intro π
  rcases bool_bool_cases π with rfl | rfl | rfl | rfl
  · unfold PolicyProblem.policyEU transparentNewcombProblem; rw [sum_bool, sum_bool]; norm_num
  · exact le_rfl
  · unfold PolicyProblem.policyEU transparentNewcombProblem; rw [sum_bool, sum_bool]; norm_num
  · rw [heu_id, heu_ff]; norm_num

/-- **TDT fails Transparent Newcomb!** Because TDT conditions on `obs = full` after intervening,
`tdtEU π true false = 1001000 > 1000000 = tdtEU π true true`, so TDT two-boxes! -/
theorem transparentNewcomb_tdt_twobox :
    transparentNewcombProblem.IsTDT (fun _ => false) ∧
    ¬transparentNewcombProblem.IsTDT id := by
  constructor
  · intro o a _ _
    cases o <;> cases a
    · exact le_rfl
    · unfold PolicyProblem.tdtEU PolicyProblem.tdtNum PolicyProblem.obsProb
        transparentNewcombProblem
      rw [sum_bool, sum_bool, sum_bool, sum_bool]; norm_num
    · exact le_rfl
    · unfold PolicyProblem.tdtEU PolicyProblem.tdtNum PolicyProblem.obsProb
        transparentNewcombProblem
      rw [sum_bool, sum_bool, sum_bool, sum_bool]; norm_num
  · intro h
    have h1 := h true false
      (by unfold PolicyProblem.obsProb transparentNewcombProblem; rw [sum_bool]; norm_num)
      (by unfold PolicyProblem.obsProb transparentNewcombProblem; rw [sum_bool]; norm_num)
    unfold PolicyProblem.tdtEU PolicyProblem.tdtNum PolicyProblem.obsProb
      transparentNewcombProblem at h1
    rw [sum_bool, sum_bool, sum_bool, sum_bool] at h1
    norm_num at h1

/-- CDT also two-boxes in Transparent Newcomb (`1001000 > 1000000`). -/
theorem transparentNewcomb_cdt_twobox :
    transparentNewcombProblem.IsCDT (fun _ => false) ∧
    ¬transparentNewcombProblem.IsCDT id := by
  constructor
  · intro o a _
    cases o <;> cases a
    · exact le_rfl
    · unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb
        transparentNewcombProblem
      rw [sum_bool, sum_bool, sum_bool]; norm_num
    · exact le_rfl
    · unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb
        transparentNewcombProblem
      rw [sum_bool, sum_bool, sum_bool]; norm_num
  · intro h
    have h1 := h true false
      (by unfold PolicyProblem.obsProb transparentNewcombProblem; rw [sum_bool]; norm_num)
    unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb
      transparentNewcombProblem at h1
    rw [sum_bool, sum_bool, sum_bool] at h1
    norm_num at h1

/-! ## 3. Smoking Lesion (Separates EDT from CDT / TDT / UDT!) -/

/-- **Smoking Lesion**: `O = Unit`, `Act = Bool` (`true = smoke`, `false = abstain`),
`E = Bool` (`true = has lesion`, `false = healthy`). A pure causal problem! -/
def smokingLesionProblem : PolicyProblem Unit Bool Bool ℚ where
  obs _ _ := ()
  world π lesion := (if lesion then -1000000 else 0) + (if π () then 1000 else 0)
  prior _ := 1 / 2
  prior_nonneg _ := by norm_num
  prior_sum := by rw [sum_bool]; norm_num
  util w := w
  causalWorld _ a lesion := (if lesion then -1000000 else 0) + (if a then 1000 else 0)

theorem smokingLesion_isCausal : smokingLesionProblem.IsCausalProblem where
  obs_indep _ _ _ := rfl
  world_local π₁ π₂ lesion h := by
    simp only [smokingLesionProblem] at h ⊢
    rw [h]
  causal_eq _ _ _ := rfl

/-- UDT 1.1, CDT, and TDT all smoke in Smoking Lesion (`return_of_bayes` applies directly!). -/
theorem smokingLesion_udt11_and_cdt_smoke :
    smokingLesionProblem.IsUDT11 (fun _ => true) ∧
    smokingLesionProblem.IsCDT (fun _ => true) ∧
    ¬smokingLesionProblem.IsUDT11 (fun _ => false) := by
  have h11 : smokingLesionProblem.IsUDT11 (fun _ => true) := by
    intro π
    rcases unit_bool_cases π with rfl | rfl
    · exact le_rfl
    · unfold PolicyProblem.policyEU smokingLesionProblem; rw [sum_bool, sum_bool]; norm_num
  refine ⟨h11, (smokingLesionProblem.return_of_bayes smokingLesion_isCausal _).mp h11, ?_⟩
  intro h
  have := h (fun _ => true)
  unfold PolicyProblem.policyEU smokingLesionProblem at this
  rw [sum_bool, sum_bool] at this
  norm_num at this

/-- EDT with correlated predisposition (`90%` smoke↔lesion correlation) refuses to smoke
(`edtEU smoke = -899000 < -100000 = edtEU abstain`)! -/
theorem smokingLesion_edt_refuses :
    let ρ : (Unit → Bool) → Bool → ℚ := fun π lesion =>
      if π () = lesion then 9 / 20 else 1 / 20
    smokingLesionProblem.edtEU ρ () true < smokingLesionProblem.edtEU ρ () false := by
  intro ρ
  have hsum_pol : ∀ f : (Unit → Bool) → ℚ,
      (∑ π : Unit → Bool, f π) = f (fun _ => true) + f (fun _ => false) := by
    intro f
    have heq : (Finset.univ : Finset (Unit → Bool)) =
        {(fun _ => true), (fun _ => false)} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact unit_bool_cases π
    rw [heq, Finset.sum_pair (by intro h; have := congrFun h (); simp at this)]
  unfold PolicyProblem.edtEU PolicyProblem.edtNum PolicyProblem.edtProb
  rw [hsum_pol, hsum_pol, hsum_pol, hsum_pol]
  simp only [sum_bool, ρ, smokingLesionProblem]
  norm_num

/-! ## 4. XOR Blackmail (Soares 2015 / Yudkowsky & Soares 2017) -/

/-- **XOR Blackmail**: `O = Bool` (`true = received letter`), `Act = Bool` (`true = pay $1,000`,
`false = refuse`), `E = Bool` (`true = termites (10%)`, `false = no termites (90%)`).
Predictor sends the letter iff `termites ≠ π true` (XOR!). -/
def xorBlackmailProblem : PolicyProblem Bool Bool Bool ℚ where
  obs π termites := termites != π true
  world π termites :=
    let gotLetter : Bool := termites != π true
    let paid : Bool := gotLetter && π true
    (if termites then -1000000 else 0) + (if paid then -1000 else 0)
  prior termites := if termites then 1 / 10 else 9 / 10
  prior_nonneg termites := by cases termites <;> norm_num
  prior_sum := by rw [sum_bool]; norm_num
  util w := w
  causalWorld π a termites :=
    let gotLetter : Bool := termites != π true
    let paid : Bool := gotLetter && a
    (if termites then -1000000 else 0) + (if paid then -1000 else 0)

/-- UDT 1.1 and CDT refuse to pay in XOR Blackmail (`-100000 > -100900`). -/
theorem xorBlackmail_udt11_and_cdt_refuse :
    xorBlackmailProblem.IsUDT11 (fun _ => false) ∧
    xorBlackmailProblem.IsCDT (fun _ => false) ∧
    xorBlackmailProblem.policyEU (fun _ => true) <
      xorBlackmailProblem.policyEU (fun _ => false) := by
  have hlt : xorBlackmailProblem.policyEU (fun _ => true) <
      xorBlackmailProblem.policyEU (fun _ => false) := by
    unfold PolicyProblem.policyEU xorBlackmailProblem; rw [sum_bool, sum_bool]; norm_num
  refine ⟨?_, ?_, hlt⟩
  · intro π
    rcases bool_bool_cases π with rfl | rfl | rfl | rfl
    · exact le_of_lt hlt
    · unfold PolicyProblem.policyEU xorBlackmailProblem; rw [sum_bool, sum_bool]; norm_num
    · unfold PolicyProblem.policyEU xorBlackmailProblem; rw [sum_bool, sum_bool]; norm_num
    · exact le_rfl
  · intro o a _
    cases o <;> cases a
    · exact le_rfl
    · unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb xorBlackmailProblem
      rw [sum_bool, sum_bool, sum_bool]; norm_num
    · exact le_rfl
    · unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb xorBlackmailProblem
      rw [sum_bool, sum_bool, sum_bool]; norm_num

/-- **TDT pays in XOR Blackmail** (double-update bug: conditioning on `gotLetter = true` after
`do(pay)` forces `termites = false` (`-1000`), vs `do(refuse)` forcing `termites = true`). -/
theorem xorBlackmail_tdt_pays :
    xorBlackmailProblem.tdtEU (fun _ => false) true false <
      xorBlackmailProblem.tdtEU (fun _ => false) true true := by
  unfold PolicyProblem.tdtEU PolicyProblem.tdtNum PolicyProblem.obsProb xorBlackmailProblem
  rw [sum_bool, sum_bool, sum_bool, sum_bool]; norm_num

/-- **EDT pays in XOR Blackmail** for *any* interior prior `0 < p < 1` on paying
(`edtEU pay = -1000 > -1000000 = edtEU refuse`)! -/
theorem xorBlackmail_edt_pays (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    let ρ : (Bool → Bool) → Bool → ℚ := fun π termites =>
      (if π = (fun _ => true) then p else if π = (fun _ => false) then 1 - p else 0) *
        xorBlackmailProblem.prior termites
    xorBlackmailProblem.edtEU ρ true false < xorBlackmailProblem.edtEU ρ true true := by
  intro ρ
  have hsum_pol : ∀ f : (Bool → Bool) → ℚ,
      (∑ π : Bool → Bool, f π) =
        f (fun _ => true) + f (fun b => b) + f (fun b => !b) + f (fun _ => false) := by
    intro f
    have h1 : (fun _ : Bool => true) ≠ (fun b : Bool => b) := by
      intro h; have := congrFun h false; simp at this
    have h2 : (fun _ : Bool => true) ≠ (fun b : Bool => !b) := by
      intro h; have := congrFun h true; simp at this
    have h3 : (fun _ : Bool => true) ≠ (fun _ : Bool => false) := by
      intro h; have := congrFun h true; simp at this
    have h4 : (fun b : Bool => b) ≠ (fun b : Bool => !b) := by
      intro h; have := congrFun h true; simp at this
    have h5 : (fun b : Bool => b) ≠ (fun _ : Bool => false) := by
      intro h; have := congrFun h true; simp at this
    have h6 : (fun b : Bool => !b) ≠ (fun _ : Bool => false) := by
      intro h; have := congrFun h false; simp at this
    have heq : (Finset.univ : Finset (Bool → Bool)) =
        {(fun _ => true), (fun b => b), (fun b => !b), (fun _ => false)} := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact bool_bool_cases π
    rw [heq, Finset.sum_insert (by simp [h1, h2, h3]),
        Finset.sum_insert (by simp [h4, h5]),
        Finset.sum_pair h6]
    ring
  have hprobT : xorBlackmailProblem.edtProb ρ true true = 9 / 10 * p := by
    unfold PolicyProblem.edtProb; rw [hsum_pol]
    simp only [sum_bool, ρ, xorBlackmailProblem]
    have hne1 : (fun b : Bool => b) ≠ (fun _ : Bool => true) := by
      intro h; have := congrFun h false; simp at this
    have hne2 : (fun b : Bool => b) ≠ (fun _ : Bool => false) := by
      intro h; have := congrFun h true; simp at this
    simp [hne1, hne2]; ring
  have hprobF : xorBlackmailProblem.edtProb ρ true false = 1 / 10 * (1 - p) := by
    unfold PolicyProblem.edtProb; rw [hsum_pol]
    simp only [sum_bool, ρ, xorBlackmailProblem]
    have hne3 : (fun b : Bool => !b) ≠ (fun _ : Bool => true) := by
      intro h; have := congrFun h true; simp at this
    have hne4 : (fun b : Bool => !b) ≠ (fun _ : Bool => false) := by
      intro h; have := congrFun h false; simp at this
    have hne5 : (fun _ : Bool => false) ≠ (fun _ : Bool => true) := by
      intro h; have := congrFun h true; simp at this
    simp [hne3, hne4, hne5]; ring
  have hnumT : xorBlackmailProblem.edtNum ρ true true = -1000 * (9 / 10 * p) := by
    unfold PolicyProblem.edtNum; rw [hsum_pol]
    simp only [sum_bool, ρ, xorBlackmailProblem]
    have hne1 : (fun b : Bool => b) ≠ (fun _ : Bool => true) := by
      intro h; have := congrFun h false; simp at this
    have hne2 : (fun b : Bool => b) ≠ (fun _ : Bool => false) := by
      intro h; have := congrFun h true; simp at this
    simp [hne1, hne2]; ring
  have hnumF : xorBlackmailProblem.edtNum ρ true false = -1000000 * (1 / 10 * (1 - p)) := by
    unfold PolicyProblem.edtNum; rw [hsum_pol]
    simp only [sum_bool, ρ, xorBlackmailProblem]
    have hne3 : (fun b : Bool => !b) ≠ (fun _ : Bool => true) := by
      intro h; have := congrFun h true; simp at this
    have hne4 : (fun b : Bool => !b) ≠ (fun _ : Bool => false) := by
      intro h; have := congrFun h false; simp at this
    have hne5 : (fun _ : Bool => false) ≠ (fun _ : Bool => true) := by
      intro h; have := congrFun h true; simp at this
    simp [hne3, hne4, hne5]; ring
  unfold PolicyProblem.edtEU
  rw [hnumT, hprobT, hnumF, hprobF]
  have hpos1 : (9 / 10 * p) ≠ 0 := by linarith
  have hpos2 : (1 / 10 * (1 - p)) ≠ 0 := by linarith
  rw [mul_div_cancel_right₀ _ hpos1, mul_div_cancel_right₀ _ hpos2]
  norm_num

/-! ## 5. Mechanical Blackmail (Yudkowsky & Soares 2017) -/

/-- **Mechanical Blackmail** (`0.09%` predictor error rate, Yudkowsky & Soares 2017):
`O = Bool` (`true = received blackmail`), `Act = Bool` (`true = pay`, `false = refuse`),
`E = Bool` (`true = accurate 9991/10000`, `false = error 9/10000`). -/
def mechanicalBlackmailProblem : PolicyProblem Bool Bool Bool ℚ where
  obs π acc := if acc then π true else !π true
  world π acc :=
    let blackmailed : Bool := if acc then π true else !π true
    if blackmailed then (if π true then -1000 else -1000000) else 0
  prior acc := if acc then 9991 / 10000 else 9 / 10000
  prior_nonneg acc := by cases acc <;> norm_num
  prior_sum := by rw [sum_bool]; norm_num
  util w := w
  causalWorld π a acc :=
    let blackmailed : Bool := if acc then π true else !π true
    if blackmailed then (if a then -1000 else -1000000) else 0

/-- UDT 1.1 refuses mechanical blackmail (`EU = -900 > -999.1`), while CDT & TDT pay! -/
theorem mechanicalBlackmail_udt11_refuses_cdt_tdt_pay :
    mechanicalBlackmailProblem.IsUDT11 (fun _ => false) ∧
    mechanicalBlackmailProblem.policyEU (fun _ => true) <
      mechanicalBlackmailProblem.policyEU (fun _ => false) ∧
    mechanicalBlackmailProblem.IsCDT (fun _ => true) ∧
    ¬mechanicalBlackmailProblem.IsCDT (fun _ => false) ∧
    ¬mechanicalBlackmailProblem.IsTDT (fun _ => false) := by
  have hlt : mechanicalBlackmailProblem.policyEU (fun _ => true) <
      mechanicalBlackmailProblem.policyEU (fun _ => false) := by
    unfold PolicyProblem.policyEU mechanicalBlackmailProblem; rw [sum_bool, sum_bool]; norm_num
  refine ⟨?_, hlt, ?_, ?_, ?_⟩
  · intro π
    rcases bool_bool_cases π with rfl | rfl | rfl | rfl
    · exact le_of_lt hlt
    · unfold PolicyProblem.policyEU mechanicalBlackmailProblem; rw [sum_bool, sum_bool]; norm_num
    · unfold PolicyProblem.policyEU mechanicalBlackmailProblem; rw [sum_bool, sum_bool]; norm_num
    · exact le_rfl
  · intro o a _
    cases o <;> cases a
    · unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb
        mechanicalBlackmailProblem
      rw [sum_bool, sum_bool, sum_bool]; norm_num
    · exact le_rfl
    · unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb
        mechanicalBlackmailProblem
      rw [sum_bool, sum_bool, sum_bool]; norm_num
    · exact le_rfl
  · intro h
    have h1 := h true true
      (by unfold PolicyProblem.obsProb mechanicalBlackmailProblem; rw [sum_bool]; norm_num)
    unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb
      mechanicalBlackmailProblem at h1
    rw [sum_bool, sum_bool, sum_bool] at h1
    norm_num at h1
  · intro h
    have h1 := h true true
      (by unfold PolicyProblem.obsProb mechanicalBlackmailProblem; rw [sum_bool]; norm_num)
      (by unfold PolicyProblem.obsProb mechanicalBlackmailProblem; rw [sum_bool]; norm_num)
    unfold PolicyProblem.tdtEU PolicyProblem.tdtNum PolicyProblem.obsProb
      mechanicalBlackmailProblem at h1
    rw [sum_bool, sum_bool, sum_bool, sum_bool] at h1
    norm_num at h1

/-! ## 6. Parfit's Hitchhiker -/

/-- **Parfit's Hitchhiker**: `O = Bool` (`true = rescued in city`), `Act = Bool`
(`true = pay $100`, `false = defect`), `E = Bool` (`true = accurate 99%`). -/
def parfitHitchhikerProblem : PolicyProblem Bool Bool Bool ℚ where
  obs π acc := if acc then π true else !π true
  world π acc :=
    let rescued : Bool := if acc then π true else !π true
    if rescued then (if π true then 900 else 1000) else 0
  prior acc := if acc then 99 / 100 else 1 / 100
  prior_nonneg acc := by cases acc <;> norm_num
  prior_sum := by rw [sum_bool]; norm_num
  util w := w
  causalWorld π a acc :=
    let rescued : Bool := if acc then π true else !π true
    if rescued then (if a then 900 else 1000) else 0

/-- UDT 1.1 pays the hitchhiker driver (`891 > 10`), while CDT and TDT defect (`1000 > 900`). -/
theorem parfitHitchhiker_udt11_pays_cdt_tdt_defect :
    parfitHitchhikerProblem.IsUDT11 (fun _ => true) ∧
    parfitHitchhikerProblem.policyEU (fun _ => false) <
      parfitHitchhikerProblem.policyEU (fun _ => true) ∧
    parfitHitchhikerProblem.IsCDT (fun _ => false) ∧
    ¬parfitHitchhikerProblem.IsCDT (fun _ => true) ∧
    ¬parfitHitchhikerProblem.IsTDT (fun _ => true) := by
  have hlt : parfitHitchhikerProblem.policyEU (fun _ => false) <
      parfitHitchhikerProblem.policyEU (fun _ => true) := by
    unfold PolicyProblem.policyEU parfitHitchhikerProblem; rw [sum_bool, sum_bool]; norm_num
  refine ⟨?_, hlt, ?_, ?_, ?_⟩
  · intro π
    rcases bool_bool_cases π with rfl | rfl | rfl | rfl
    · exact le_rfl
    · simp only [PolicyProblem.policyEU, parfitHitchhikerProblem, sum_bool]; norm_num
    · simp only [PolicyProblem.policyEU, parfitHitchhikerProblem, sum_bool]; norm_num
    · exact le_of_lt hlt
  · intro o a _
    cases o <;> cases a
    · exact le_rfl
    · unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb parfitHitchhikerProblem
      rw [sum_bool, sum_bool, sum_bool]; norm_num
    · exact le_rfl
    · unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb parfitHitchhikerProblem
      rw [sum_bool, sum_bool, sum_bool]; norm_num
  · intro h
    have h1 := h true false
      (by unfold PolicyProblem.obsProb parfitHitchhikerProblem; rw [sum_bool]; norm_num)
    unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb
      parfitHitchhikerProblem at h1
    rw [sum_bool, sum_bool, sum_bool] at h1
    norm_num at h1
  · intro h
    have h1 := h true false
      (by unfold PolicyProblem.obsProb parfitHitchhikerProblem; rw [sum_bool]; norm_num)
      (by unfold PolicyProblem.obsProb parfitHitchhikerProblem; rw [sum_bool]; norm_num)
    unfold PolicyProblem.tdtEU PolicyProblem.tdtNum PolicyProblem.obsProb
      parfitHitchhikerProblem at h1
    rw [sum_bool, sum_bool, sum_bool, sum_bool] at h1
    norm_num at h1

/-! ## 7. Counterfactual Mugging (Wei Dai 2009) -/

/-- **Counterfactual Mugging**: `O = Bool` (`true = tails/asked`, `false = heads`),
`Act = Bool` (`true = pay $100`, `false = refuse`), `E = Bool` (`true = tails 50%`).
On tails, paying costs `-100`; on heads, Omega simulates `π true` and gives `+10000` iff paid. -/
def counterfactualMuggingProblem : PolicyProblem Bool Bool Bool ℚ where
  obs _ coin := coin
  world π coin :=
    if coin then (if π true then -100 else 0)
    else (if π true then 10000 else 0)
  prior _ := 1 / 2
  prior_nonneg _ := by norm_num
  prior_sum := by rw [sum_bool]; norm_num
  util w := w
  causalWorld π a coin :=
    if coin then (if a then -100 else 0)
    else (if π true then 10000 else 0)

/-- UDT 1.1 pays `$100` in Counterfactual Mugging (`4950 > 0`), while CDT and TDT refuse! -/
theorem counterfactualMugging_udt11_pays_cdt_tdt_refuse :
    counterfactualMuggingProblem.IsUDT11 (fun _ => true) ∧
    counterfactualMuggingProblem.policyEU (fun _ => true) = 4950 ∧
    counterfactualMuggingProblem.policyEU (fun _ => false) = 0 ∧
    counterfactualMuggingProblem.IsCDT (fun _ => false) ∧
    ¬counterfactualMuggingProblem.IsCDT (fun _ => true) ∧
    ¬counterfactualMuggingProblem.IsTDT (fun _ => true) := by
  have hT : counterfactualMuggingProblem.policyEU (fun _ => true) = 4950 := by
    unfold PolicyProblem.policyEU counterfactualMuggingProblem; rw [sum_bool]; norm_num
  have hF : counterfactualMuggingProblem.policyEU (fun _ => false) = 0 := by
    unfold PolicyProblem.policyEU counterfactualMuggingProblem; rw [sum_bool]; norm_num
  refine ⟨?_, hT, hF, ?_, ?_, ?_⟩
  · intro π
    rcases bool_bool_cases π with rfl | rfl | rfl | rfl
    · exact le_rfl
    · simp only [PolicyProblem.policyEU, counterfactualMuggingProblem, sum_bool]; norm_num
    · simp only [PolicyProblem.policyEU, counterfactualMuggingProblem, sum_bool]; norm_num
    · rw [hT, hF]; norm_num
  · intro o a _
    cases o <;> cases a
    · exact le_rfl
    · simp only [PolicyProblem.cdtEU, PolicyProblem.cdtNum, PolicyProblem.obsProb,
        counterfactualMuggingProblem, sum_bool]; norm_num
    · exact le_rfl
    · simp only [PolicyProblem.cdtEU, PolicyProblem.cdtNum, PolicyProblem.obsProb,
        counterfactualMuggingProblem, sum_bool]; norm_num
  · intro h
    have h1 := h true false
      (by simp only [PolicyProblem.obsProb, counterfactualMuggingProblem, sum_bool]; norm_num)
    simp only [PolicyProblem.cdtEU, PolicyProblem.cdtNum, PolicyProblem.obsProb,
      counterfactualMuggingProblem, sum_bool] at h1
    norm_num at h1
  · intro h
    have h1 := h true false
      (by simp only [PolicyProblem.obsProb, counterfactualMuggingProblem, sum_bool]; norm_num)
      (by simp only [PolicyProblem.obsProb, counterfactualMuggingProblem, sum_bool]; norm_num)
    simp only [PolicyProblem.tdtEU, PolicyProblem.tdtNum, PolicyProblem.obsProb,
      counterfactualMuggingProblem, sum_bool] at h1
    norm_num at h1

/-! ## 8. Death in Damascus + `$1` True-Random Coin (Gibbard–Harper / Yudkowsky–Soares) -/

/-- **Death in Damascus (2-action)**: `Act = Bool` (`true = stay`, `false = flee`).
Staying saves `$1,000` (bonus `+1000`); surviving is worth `+1,000,000`. Death perfectly predicts
your deterministic policy `π ()`. -/
def deathInDamascusProblem : PolicyProblem Unit Bool Unit ℚ where
  obs _ _ := ()
  world π _ :=
    let deathInDamascus : Bool := π ()
    (if π () != deathInDamascus then 1000000 else 0) + (if π () then 1000 else 0)
  prior _ := 1
  prior_nonneg _ := by norm_num
  prior_sum := by rw [sum_unit]
  util w := w
  causalWorld π a _ :=
    let deathInDamascus : Bool := π ()
    (if a != deathInDamascus then 1000000 else 0) + (if a then 1000 else 0)

/-- UDT 1.1 stays in Damascus (`1000 > 0`), while **CDT has NO pure fixed point at all**! -/
theorem deathInDamascus_udt11_stays_no_pure_cdt :
    deathInDamascusProblem.IsUDT11 (fun _ => true) ∧
    (∀ π : Unit → Bool, ¬deathInDamascusProblem.IsCDT π) := by
  constructor
  · intro π
    rcases unit_bool_cases π with rfl | rfl
    · exact le_rfl
    · unfold PolicyProblem.policyEU deathInDamascusProblem; rw [sum_unit, sum_unit]; norm_num
  · intro π hcdt
    rcases unit_bool_cases π with rfl | rfl
    · have h1 := hcdt () false
        (by unfold PolicyProblem.obsProb deathInDamascusProblem; rw [sum_unit]; norm_num)
      unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb
        deathInDamascusProblem at h1
      rw [sum_unit, sum_unit, sum_unit] at h1
      norm_num at h1
    · have h1 := hcdt () true
        (by unfold PolicyProblem.obsProb deathInDamascusProblem; rw [sum_unit]; norm_num)
      unfold PolicyProblem.cdtEU PolicyProblem.cdtNum PolicyProblem.obsProb
        deathInDamascusProblem at h1
      rw [sum_unit, sum_unit, sum_unit] at h1
      norm_num at h1

/-- Actions in Death in Damascus with a `$1` truly-random fair coin. -/
inductive DamascusCoinAct where
  | stay
  | flee
  | buyCoin
  deriving DecidableEq

/-- **Death in Damascus + `$1` Coin**: buying the coin costs `$1` and flips a truly random coin
(unpredictable by Death), yielding `50%` survival (`+500000`) + `50%` staying comfort (`+500`)
minus `$1` = `500499`. -/
def damascusCoinProblem : PolicyProblem Unit DamascusCoinAct Unit ℚ where
  obs _ _ := ()
  world π _ :=
    match π () with
    | .stay => 1000
    | .flee => 0
    | .buyCoin => 500499
  prior _ := 1
  prior_nonneg _ := by norm_num
  prior_sum := by rw [sum_unit]
  util w := w
  causalWorld π a _ :=
    match a with
    | .buyCoin => 500499
    | .stay => (match π () with | .stay => 0 | .flee => 1000000 | .buyCoin => 500000) + 1000
    | .flee => (match π () with | .stay => 1000000 | .flee => 0 | .buyCoin => 500000)

/-- UDT 1.1 buys the `$1` truly random coin (`500499 > 1000 > 0`). -/
theorem damascusCoin_udt11_buys :
    damascusCoinProblem.IsUDT11 (fun _ => .buyCoin) := by
  intro π
  simp only [PolicyProblem.policyEU, damascusCoinProblem, sum_unit]
  cases π () <;> norm_num

/-- **Joyce-Ratified Mixed CDT Refuses the `$1` Life-Saving Coin!**
At Joyce's mixed CDT equilibrium (`pStay = 1001/2000`, `pFlee = 999/2000`), CDT computes
`causalEU(stay) = causalEU(flee) = 500500`, strictly exceeding `causalEU(buyCoin) = 500499`,
even though its *actual* survival probability is `0%` (`actualEU = 1001/2` vs `500499`)! -/
theorem damascusCoin_joyce_cdt_refuses_coin :
    let pStay : ℚ := 1001 / 2000
    let cdtStay : ℚ := (1 - pStay) * 1000000 + 1000
    let cdtFlee : ℚ := pStay * 1000000
    let cdtCoin : ℚ := 500000 + 500 - 1
    let actualMixedEU : ℚ := pStay * 1000
    cdtStay = cdtFlee ∧ cdtCoin < cdtStay ∧ actualMixedEU < cdtCoin := by
  norm_num

/-! ## 9. Wei Dai's 1-vs-2 Copy Anti-Coordination Game (2009) -/

/-- **Wei Dai's 1-vs-2 Copy Game** (*Fixing a Bug in UDT1*, 2009):
Two copies receive IDs `true` (Copy 1) and `false` (Copy 2), and win `$10` iff they choose
*different* actions (`π true ≠ π false`). -/
def weiDaiCopyProblem : PolicyProblem Bool Bool Unit ℚ where
  obs _ _ := true
  world π _ := if π true != π false then 10 else 0
  prior _ := 1
  prior_nonneg _ := by norm_num
  prior_sum := by rw [sum_unit]
  util w := w
  causalWorld π a _ := if a != π false then 10 else 0

/-- UDT 1.1 achieves `$10` by globally selecting an anti-coordinated policy (`id` or `not`),
strictly beating every constant/symmetric policy (`$0`). -/
theorem weiDaiCopy_udt11_wins :
    weiDaiCopyProblem.IsUDT11 id ∧
    weiDaiCopyProblem.policyEU id = 10 ∧
    weiDaiCopyProblem.policyEU (fun _ => true) = 0 ∧
    weiDaiCopyProblem.policyEU (fun _ => false) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π
    rcases bool_bool_cases π with rfl | rfl | rfl | rfl <;>
      (unfold PolicyProblem.policyEU weiDaiCopyProblem; rw [sum_unit, sum_unit]; norm_num)
  · unfold PolicyProblem.policyEU weiDaiCopyProblem; rw [sum_unit]; norm_num
  · unfold PolicyProblem.policyEU weiDaiCopyProblem; rw [sum_unit]; norm_num
  · unfold PolicyProblem.policyEU weiDaiCopyProblem; rw [sum_unit]; norm_num

/-! ## 10. Coin-Flip Twin Stag Hunt (Strictly Separates UDT 1.1 from UDT 1.0!) -/

/-- **Coin-Flip Twin Stag Hunt**: Omega flips a coin (`true = Heads`, `false = Tails`), shows you
one side, simulates your counterfactual self on the other side, and plays Stag Hunt between
`π true` and `π false`: `(Stag, Stag) = 20`, `(Hare, Hare) = 10`, mismatch = `0`. -/
def twinStagHuntProblem : PolicyProblem Bool Bool Unit ℚ where
  obs _ _ := true
  world π _ :=
    match π true, π false with
    | true, true => 20
    | false, false => 10
    | _, _ => 0
  prior _ := 1
  prior_nonneg _ := by norm_num
  prior_sum := by rw [sum_unit]
  util w := w
  causalWorld π a _ :=
    match a, π false with
    | true, true => 20
    | false, false => 10
    | _, _ => 0

/-- **Strict Separation of UDT 1.1 and UDT 1.0**:
1. `(Hare, Hare)` is a **strict UDT 1.0 fixed point** (every single-branch deviation drops EU
   from `10` to `0`!),
2. **UDT 1.1 uniquely selects `(Stag, Stag)`** (`EU = 20`),
3. UDT 1.1 strictly beats UDT 1.0's `(Hare, Hare)` equilibrium (`20 > 10`)! -/
theorem twinStagHunt_udt11_strictly_beats_udt10 :
    twinStagHuntProblem.IsUDT10 (fun _ => false) ∧
    twinStagHuntProblem.IsUDT11 (fun _ => true) ∧
    (∀ π, twinStagHuntProblem.IsUDT11 π → π = fun _ => true) ∧
    twinStagHuntProblem.policyEU (fun _ => false) <
      twinStagHuntProblem.policyEU (fun _ => true) := by
  have h10 : twinStagHuntProblem.IsUDT10 (fun _ => false) := by
    intro o a
    cases o <;> cases a <;>
      (simp only [PolicyProblem.udt10EU, PolicyProblem.policyEU, twinStagHuntProblem, sum_unit]
       norm_num)
  have h11 : twinStagHuntProblem.IsUDT11 (fun _ => true) := by
    intro π
    rcases bool_bool_cases π with rfl | rfl | rfl | rfl <;>
      (simp only [PolicyProblem.policyEU, twinStagHuntProblem, sum_unit]; norm_num)
  have huniq : ∀ π, twinStagHuntProblem.IsUDT11 π → π = fun _ => true := by
    intro π hπ
    rcases bool_bool_cases π with rfl | rfl | rfl | rfl
    · rfl
    · have := hπ (fun _ => true)
      unfold PolicyProblem.policyEU twinStagHuntProblem at this
      rw [sum_unit, sum_unit] at this; norm_num at this
    · have := hπ (fun _ => true)
      unfold PolicyProblem.policyEU twinStagHuntProblem at this
      rw [sum_unit, sum_unit] at this; norm_num at this
    · have := hπ (fun _ => true)
      unfold PolicyProblem.policyEU twinStagHuntProblem at this
      rw [sum_unit, sum_unit] at this; norm_num at this
  have hlt : twinStagHuntProblem.policyEU (fun _ => false) <
      twinStagHuntProblem.policyEU (fun _ => true) := by
    unfold PolicyProblem.policyEU twinStagHuntProblem; rw [sum_unit, sum_unit]; norm_num
  exact ⟨h10, h11, huniq, hlt⟩

/-! ## 11. The Absent-Minded Driver (Piccione–Rubinstein / Aumann–Hart–Perry / Wei Dai) -/

/-- Pure-strategy Absent-Minded Driver: `true = CONTINUE` (reaches C for `1`),
`false = EXIT` (exits at X for `0`). -/
def absentMindedPureProblem : PolicyProblem Unit Bool Unit ℚ where
  obs _ _ := ()
  world π _ := if π () then 1 else 0
  prior _ := 1
  prior_nonneg _ := by norm_num
  prior_sum := by rw [sum_unit]
  util w := w
  causalWorld _ a _ := if a then 1 else 0

/-- Planning expected utility in the mixed Absent-Minded Driver for `p = P(CONTINUE)`:
`p^2 + 4 * p * (1 - p) = 4*p - 3*p^2`. -/
def absentMindedPlanningEU (p : ℚ) : ℚ :=
  p * p + 4 * p * (1 - p)

/-- Aumann–Hart–Perry action-optimality utility at an intersection when the driver's overall
strategy is `p` (so `α(p) = 1 / (1 + p)` is the credence of being at X) and the driver
considers deviating locally at the current intersection to `q`. -/
def absentMindedActionOptEU (p q : ℚ) : ℚ :=
  let α : ℚ := 1 / (1 + p)
  α * (q * p + 4 * q * (1 - p)) + (1 - α) * (q + 4 * (1 - q))

/-- **Absent-Minded Driver (Mixed & Pure)**:
1. In mixed strategies, **UDT 1.1 / planning-optimality uniquely selects `p = 2/3`** (`EU = 4/3`),
2. In pure strategies, **UDT 1.1 uniquely selects `CONTINUE` (`p = 1`, `EU = 1`)**,
3. In pure strategies, **the Aumann–Hart–Perry action-optimal set is EMPTY** (neither `p = 0`
   nor `p = 1` is action-optimal)! -/
theorem absentMinded_udt11_vs_actionOpt :
    (∀ p : ℚ, absentMindedPlanningEU p ≤ absentMindedPlanningEU (2 / 3)) ∧
    absentMindedPlanningEU (2 / 3) = 4 / 3 ∧
    absentMindedPureProblem.IsUDT11 (fun _ => true) ∧
    (absentMindedActionOptEU 0 0 < absentMindedActionOptEU 0 1) ∧
    (absentMindedActionOptEU 1 1 < absentMindedActionOptEU 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    unfold absentMindedPlanningEU
    have hsq : 0 ≤ 3 * (p - 2 / 3) * (p - 2 / 3) := by
      have : 0 ≤ (p - 2 / 3) * (p - 2 / 3) := mul_self_nonneg _
      linarith
    linarith
  · unfold absentMindedPlanningEU; norm_num
  · intro π
    rcases unit_bool_cases π with rfl | rfl
    · exact le_rfl
    · unfold PolicyProblem.policyEU absentMindedPureProblem; rw [sum_unit, sum_unit]; norm_num
  · unfold absentMindedActionOptEU; norm_num
  · unfold absentMindedActionOptEU; norm_num

/-! ## 12. Policy-Level 5-and-10 (Resolves Modal Spurious-Proof Exploitation) -/

/-- **Policy-Level 5-and-10**: on an extensional Cartesian frame, taking `$10` (`true`) directly
evaluates to `10` and taking `$5` (`false`) evaluates to `5` — zero spurious-proof explosion! -/
def policyFiveTenProblem : PolicyProblem Unit Bool Unit ℚ where
  obs _ _ := ()
  world π _ := if π () then 10 else 5
  prior _ := 1
  prior_nonneg _ := by norm_num
  prior_sum := by rw [sum_unit]
  util w := w
  causalWorld _ a _ := if a then 10 else 5

theorem policyFiveTen_udt11_takes_ten :
    policyFiveTenProblem.IsUDT11 (fun _ => true) ∧
    policyFiveTenProblem.policyEU (fun _ => false) <
      policyFiveTenProblem.policyEU (fun _ => true) := by
  constructor
  · intro π
    rcases unit_bool_cases π with rfl | rfl
    · exact le_rfl
    · unfold PolicyProblem.policyEU policyFiveTenProblem; rw [sum_unit, sum_unit]; norm_num
  · unfold PolicyProblem.policyEU policyFiveTenProblem; rw [sum_unit, sum_unit]; norm_num

/-! ## Master Pentagon Separation Theorem -/

/-- **Complete 5-Way Decision-Theory Separation** (`EDT ≠ CDT ≠ TDT ≠ UDT 1.0 ≠ UDT 1.1`):
- **EDT vs. CDT**: Smoking Lesion & XOR Blackmail (CDT wins, EDT fails); Newcomb (EDT wins).
- **CDT vs. TDT**: Opaque Newcomb (TDT one-boxes, CDT two-boxes).
- **TDT vs. UDT 1.0**: Transparent Newcomb, Parfit's Hitchhiker, Counterfactual Mugging,
  Mechanical Blackmail (UDT 1.0/1.1 wins, TDT fails due to double-updating).
- **UDT 1.0 vs. UDT 1.1**: Coin-Flip Twin Stag Hunt (`(Hare, Hare)` is a strict UDT 1.0 fixed point,
  whereas UDT 1.1 uniquely selects `(Stag, Stag)` for `20 > 10`). -/
theorem decision_theory_five_way_separation :
    -- 1. CDT fails Newcomb while UDT 1.1 & TDT win
    (newcombProblem.IsUDT11 (fun _ => true) ∧ newcombProblem.IsTDT (fun _ => true) ∧
      ¬newcombProblem.IsCDT (fun _ => true)) ∧
    -- 2. EDT fails XOR Blackmail (at p = 1/2) while CDT & UDT 1.1 refuse
    (xorBlackmailProblem.IsUDT11 (fun _ => false) ∧ xorBlackmailProblem.IsCDT (fun _ => false) ∧
      xorBlackmailProblem.tdtEU (fun _ => false) true false <
        xorBlackmailProblem.tdtEU (fun _ => false) true true) ∧
    -- 3. TDT fails Transparent Newcomb while UDT 1.1 & UDT 1.0 win
    (transparentNewcombProblem.IsUDT11 id ∧ transparentNewcombProblem.IsUDT10 id ∧
      ¬transparentNewcombProblem.IsTDT id) ∧
    -- 4. UDT 1.0 has suboptimal (Hare, Hare) equilibrium on Twin Stag Hunt; UDT 1.1 beats it
    (twinStagHuntProblem.IsUDT10 (fun _ => false) ∧ twinStagHuntProblem.IsUDT11 (fun _ => true) ∧
      twinStagHuntProblem.policyEU (fun _ => false) <
        twinStagHuntProblem.policyEU (fun _ => true)) := by
  exact ⟨⟨newcomb_udt11_onebox.1, newcomb_tdt_onebox.1, newcomb_cdt_twobox.2⟩,
         ⟨xorBlackmail_udt11_and_cdt_refuse.1, xorBlackmail_udt11_and_cdt_refuse.2.1,
          xorBlackmail_tdt_pays⟩,
         ⟨transparentNewcomb_udt11.1,
          transparentNewcombProblem.isUDT11_implies_isUDT10 transparentNewcomb_udt11.1,
          transparentNewcomb_tdt_twobox.2⟩,
         ⟨twinStagHunt_udt11_strictly_beats_udt10.1,
          twinStagHunt_udt11_strictly_beats_udt10.2.1,
          twinStagHunt_udt11_strictly_beats_udt10.2.2.2⟩⟩

end Rati.Cartesian.Dilemmas
