/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.DemandSignal
import Rati.Bridge.LemmaReuse

/-!
# Transferring a purchase policy to new workloads

The policy sees a signal and chooses one action from a finite menu. Compare
it on deployment workloads to the best policy with the same signal. The
forecast can come from a fitted model or conditional averages on an earlier
sample. Deployment frequencies weight the errors, even when the training
sample had different signal frequencies.

All results are finite identities or conditional guarantees. Training fit
alone gives no bound on the change in conditional utilities.
-/

namespace Rati.Bridge.AcquisitionTransfer

open Rati.Math Rati.Learning Rati.Bridge.DemandSignal Rati.Bridge.LemmaReuse

section Margins

variable {A : Type} [Fintype A] [Nonempty A]

/-- Only differences between action errors affect a comparison. -/
def oscillation (e : A → ℚ) := finMax e - finMin e

theorem oscillation_shift (e : A → ℚ) (c : ℚ) :
    oscillation (fun a => e a + c) = oscillation e := by
  rw [oscillation, finMax_add_const, finMin_add_const, add_sub_add_right_eq_sub, oscillation]

theorem diff_le (e : A → ℚ) (a b : A) : e a - e b ≤ oscillation e :=
  sub_le_sub (le_finMax e a) (finMin_le e b)

/-- A sharp robustness test for one signal. A challenger can be raised
by the entire error range while leaving every other prediction unchanged.
Zero slack tests whether the chosen action stays optimal, allowing ties. -/
theorem robust_iff (p : A → ℚ) (chosen : A) {radius slack : ℚ}
    (hr : 0 ≤ radius) (hs : 0 ≤ slack) :
    (∀ actual : A → ℚ, oscillation (fun a => actual a - p a) ≤ radius →
      finMax actual - actual chosen ≤ slack) ↔
      ∀ b, b ≠ chosen → radius ≤ p chosen - p b + slack := by
  classical
  constructor
  · intro safe b other
    let actual (a : A) := p a + if a = b then radius else 0
    have budget : oscillation (fun a => actual a - p a) ≤ radius := by
      have eq : (fun a => actual a - p a) = fun a => if a = b then radius else 0 := by
        funext a
        simp [actual]
      rw [eq, oscillation]
      refine (sub_le_self _ (le_finMin_iff.mpr fun a => ?_)).trans (finMax_le_iff.mpr fun a => ?_)
      all_goals split <;> first | exact hr | exact le_rfl
    have hit := (le_finMax actual b).trans (sub_le_iff_le_add.mp (safe actual budget))
    simp only [actual, ↓reduceIte, ite_eq_right other.symm, add_zero] at hit
    linarith
  · intro gaps actual err
    refine sub_le_iff_le_add.mpr (finMax_le_iff.mpr fun b => ?_)
    by_cases same : b = chosen
    · rw [same]
      exact le_add_of_nonneg_left hs
    have bound := (diff_le _ b chosen).trans err
    linarith [gaps b same]

end Margins

variable {X S A : Type} [Fintype X] [DecidableEq S]
  (μ : ProbDist X ℚ) (u : X → A → ℚ) (signal : X → S)

def mass (s : S) := ∑ x with signal x = s, μ x

theorem mass_nonneg (s : S) : 0 ≤ mass μ signal s :=
  Finset.sum_nonneg fun x _ => μ.nonneg x

/-- Conditional utility. A signal absent from the given law gives every
action score zero, so optimizing there leaves the tie-break unconstrained. -/
def mean (s : S) (a : A) := score μ u signal s a / mass μ signal s

theorem score_eq (s : S) (a : A) :
    score μ u signal s a = mass μ signal s * mean μ u signal s a := by
  unfold mean
  by_cases h : mass μ signal s = 0
  · rw [h, zero_mul]
    have zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => μ.nonneg x)).mp (show (∑ x with signal x = s, μ x) = 0 from h)
    exact Finset.sum_eq_zero fun x hx => by rw [zero x hx, zero_mul]
  · exact (mul_div_cancel₀ _ h).symm

def error (p : S → A → ℚ) (s : S) (a : A) := mean μ u signal s a - p s a

variable [Fintype S]

section Menu

variable [Fintype A] [Nonempty A]

theorem optimal_iff (d : S → A) :
    payoff μ u signal d = value μ u signal ↔
      ∀ s a, mean μ u signal s a ≤ mean μ u signal s (d s) := by
  rw [attains_iff]
  constructor
  · exact fun h s a => div_le_div_of_nonneg_right (h s a) (mass_nonneg μ signal s)
  · intro h s a
    rw [score_eq, score_eq]
    exact mul_le_mul_of_nonneg_left (h s a) (mass_nonneg μ signal s)

/-- Exact regret on the new law. Within each cell the two signed prediction
errors matter only through their difference, less the predicted advantage
of the chosen action. The comparator optimizes on the deployment law. -/
theorem regret_eq (p : S → A → ℚ) (d best : S → A)
    (opt : payoff μ u signal best = value μ u signal) :
    value μ u signal - payoff μ u signal d =
      ∑ s, mass μ signal s *
        ((error μ u signal p s (best s) - error μ u signal p s (d s)) -
          (p s (d s) - p s (best s))) := by
  rw [← opt, payoff_eq, payoff_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [score_eq, score_eq]
  unfold error
  ring

/-- Allow the decision procedure itself to be suboptimal for its forecast. -/
theorem regret_le (p : S → A → ℚ) (d : S → A) (slack : S → ℚ)
    (fit : ∀ s a, p s a - p s (d s) ≤ slack s) :
    value μ u signal - payoff μ u signal d ≤
      ∑ s, mass μ signal s * (oscillation (error μ u signal p s) + slack s) := by
  obtain ⟨best, opt⟩ := finMax_exists (payoff μ u signal)
  rw [regret_eq μ u signal p d best opt.symm]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (mass_nonneg μ signal s)
  rw [sub_eq_add_neg, neg_sub]
  exact add_le_add (diff_le _ _ _) (fit s (best s))

/-- After paying for the signal, the fitted policy still beats every
constant plan if the deployment premium covers both error and price. -/
theorem beats_blind (p : S → A → ℚ) (d : S → A) (price : ℚ)
    (fit : ∀ s a, p s a ≤ p s (d s))
    (budget : (∑ s, mass μ signal s * oscillation (error μ u signal p s)) + price <
      value μ u signal - blind μ u) (a : A) :
    (μ.expect fun x => u x a) < payoff μ u signal d - price := by
  have bound := regret_le μ u signal p d (fun _ => 0)
    (fun s b => sub_nonpos.mpr (fit s b))
  simp only [add_zero] at bound
  have fixed : (μ.expect fun x => u x a) ≤ blind μ u :=
    le_finMax (fun b => μ.expect fun x => u x b) a
  linarith

/-- Training and deployment can use different sets of workloads.
Only the shared signal and action menu must agree. -/
theorem trained_regret {Y : Type} [Fintype Y] (ν : ProbDist Y ℚ) (v : Y → A → ℚ)
    (observed : Y → S) (d : S → A) (fit : payoff ν v observed d = value ν v observed) :
    value μ u signal - payoff μ u signal d ≤
      ∑ s, mass μ signal s * oscillation (error μ u signal (mean ν v observed) s) := by
  have good := (optimal_iff ν v observed d).mp fit
  simpa only [add_zero] using regret_le μ u signal (mean ν v observed) d (fun _ => 0)
    (fun s a => sub_nonpos.mpr (good s a))

/-- No decision needs to change when every challenger is behind by at
least the range of prediction errors for that signal. Signals absent
from deployment impose no margin requirement. -/
theorem survives (p : S → A → ℚ) (d : S → A)
    (margin : ∀ s, 0 < mass μ signal s → ∀ b, b ≠ d s →
      oscillation (error μ u signal p s) ≤ p s (d s) - p s b) :
    payoff μ u signal d = value μ u signal := by
  apply (optimal_iff μ u signal d).mpr
  intro s b
  rcases (mass_nonneg μ signal s).eq_or_lt with absent | live
  · simp [mean, ← absent]
  have hr : 0 ≤ oscillation (error μ u signal p s) := sub_nonneg.mpr (finMin_le_finMax _)
  have safe := (robust_iff (p s) (d s) hr (le_refl 0)).mpr (by simpa using margin s live)
  exact (le_finMax _ b).trans (sub_nonpos.mp (safe (mean μ u signal s) le_rfl))

end Menu

section Purchase

variable (row : X → Ledger) (prize fee setup : ℚ)

/-- Buy one lemma for this workload or pass at zero incremental value. -/
def purchase (x : X) (buy : Bool) : ℚ := if buy then (row x).net prize fee setup else 0

omit [Fintype S] in
theorem purchase_score (s : S) :
    score μ (purchase row prize fee setup) signal s true =
      (∑ x with signal x = s, μ x *
        (prize * (row x).extra + (row x).saved - fee * (row x).uses)) -
      mass μ signal s * setup := by
  simp only [score, purchase, Ledger.net, Ledger.gross, ↓reduceIte, mul_sub, mass,
    Finset.sum_sub_distrib, Finset.sum_mul]

/-- Buy exactly at strictly positive predicted net gain. Regret is the
absolute weighted net gain on cells where the sign decision disagrees
with the optimal one. A disagreement at a true tie costs zero. -/
theorem purchase_regret (p : S → ℚ) :
    let u := purchase row prize fee setup
    value μ u signal - payoff μ u signal (fun s => decide (0 < p s)) =
      ∑ s, let v := score μ u signal s true
           if decide (0 < p s) = decide (0 < v) then 0 else |v| := by
  intro buy
  rw [value_eq, payoff_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have pass : score μ buy signal s false = 0 := by simp [score, buy, purchase]
  rw [finMax_bool, pass]
  by_cases h : 0 < score μ buy signal s true
  · by_cases hp : 0 < p s <;> simp [hp, pass, h, abs_of_pos h, max_eq_left h.le]
  · by_cases hp : 0 < p s <;>
      simp [hp, pass, h, abs_of_nonpos (not_lt.mp h), max_eq_right (not_lt.mp h)]

/-- In a buy/pass decision only the signed net gain needs predicting.
The deployment-weighted absolute error bounds regret with constant one. -/
theorem purchase_regret_le (p : S → ℚ) :
    let u := purchase row prize fee setup
    value μ u signal - payoff μ u signal (fun s => decide (0 < p s)) ≤
      ∑ s, mass μ signal s * |mean μ u signal s true - p s| := by
  intro buy
  let pred (s : S) (b : Bool) := if b then p s else 0
  let d (s : S) := decide (0 < p s)
  have fit (s : S) (a : Bool) : pred s a - pred s (d s) ≤ 0 := by
    by_cases h : 0 < p s
    · cases a <;> simp [pred, d, h, h.le]
    · cases a <;> simp [pred, d, h, not_lt.mp h]
  have pass (s : S) : mean μ buy signal s false = 0 := by
    simp [mean, score, buy, purchase]
  simpa only [add_zero, oscillation, finMax_bool, finMin_bool, error, pass, pred,
    Bool.false_eq_true, ↓reduceIte, sub_zero, max_sub_min_eq_abs'] using
    regret_le μ buy signal pred d (fun _ => 0) fit

end Purchase

end Rati.Bridge.AcquisitionTransfer
