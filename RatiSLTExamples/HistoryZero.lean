/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuadraticPosterior
import RatiSLTExamples.ExpectedCosts
import RatiSLTExamples.HistoryMixture

/-!
# Joint uncertainty about the amplitude and speed of a vanishing mismatch

At zero reward the actions are fair. Even on one such history, any
independent speed prior on [0,1/2] gives consistent inference in both
the direct and the latent amplitude model. Bounds on the expected
cost are uniform over all choices of the speed weights on each record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Rati.Learning MeasureTheory Set SingularLearningTheory Filter ProbeRates
open scoped ENNReal Topology

variable {n : ℕ}

def direct (ν : Measure ℝ) (a : Fin n → Bool) :=
  mixedCost volume (Icc (-1 : ℝ) 1) (fun x => x ^ 2) id ν a

def latent (ν : Measure ℝ) (a : Fin n → Bool) :=
  mixedCost volume box (fun w => w 0 ^ 2) (fun w => w 0 * w 1) ν a

private theorem base_fun : base = fun w => w 0 ^ 2 * w 1 ^ 2 := rfl

private theorem box_finite : volume box ≠ ⊤ :=
  prior_zero ▸ prior_finite (a := 0) le_rfl

private theorem product_exponents :
    HasLLCExponentsOn volume box (fun w => (w 0 * w 1) ^ 2) (1/2) 2 := by
  simp only [mul_pow]
  rw [← prior_zero]
  exact base_plain

/-- Bounds hold even if we choose speed weights after reading the actions. -/
theorem mean_upper :
    ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ n, 1 ≤ n → 4 ≤ logSize n →
      ∀ ν : (Fin n → Bool) → Measure ℝ, (∀ a, IsLocallyFiniteMeasure (ν a)) →
      (fair n).expect (fun a => direct (ν a) a) ≤ C / logSize n ∧
      (fair n).expect (fun a => latent (ν a) a) ≤ D / Real.log (logSize n) := by
  obtain ⟨C, hC, hc⟩ := signal_mean (f := id) ShiftedQuadratic.square_exponents
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne measurable_id (fun _ hw => abs_le.mpr hw)
  obtain ⟨B, hB, hb⟩ := signal_mean (f := fun w : W => w 0 * w 1) product_exponents
    box_measurable box_finite (by fun_prop) (fun _ hw => abs_prod_le hw)
  refine ⟨C, hC, 8 + 2*B, by positivity, fun n hn hl ν hν =>
    ⟨hc n hn hl ν hν, ?_⟩⟩
  refine coordinate_mean_bound (fair n) (fun a => blend (ν a) a)
    (fun a => @continuous_blend n (ν a) (hν a) a) (fun _ => blend_nonneg _ _) hB
    (by linarith : 1 < logSize n) ?_
  simpa only [mixedCost, base_fun, mul_pow] using hb n hn hl ν hν

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool}

/-- A common event for all sequences of speed priors. At a fixed truth
one can even choose the sequence separately for each action history. -/
theorem ae_zero (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ ν : ℕ → Measure ℝ, (∀ n, IsLocallyFiniteMeasure (ν n)) →
      Tendsto (fun n => direct (n := n) (ν n) (fun i => X i ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => latent (n := n) (ν n) (fun i => X i ω)) atTop (𝓝 0) := by
  filter_upwards [ae_fluctuation hiid] with ω h
  intro ν hν
  refine ⟨signal_limit (f := id) ShiftedQuadratic.square_exponents measurableSet_Icc
    isCompact_Icc.measure_lt_top.ne measurable_id (fun _ hw => abs_le.mpr hw) h ν hν, ?_⟩
  have ht := signal_limit (f := fun w : W => w 0 * w 1) product_exponents
    box_measurable box_finite (by fun_prop) (fun _ hw => abs_prod_le hw) h ν hν
  refine coordinate_cost_tendsto_zero
    (L := fun n => blend (ν n) (n := n) (fun i => X i ω))
    (fun n => @continuous_blend n (ν n) (hν n) _) (fun _ => blend_nonneg _ _) ?_
  simpa only [mixedCost, base_fun, mul_pow] using ht

def slow := Measure.dirac (1/2 : ℝ)

theorem blend_slow (a : Fin n → Bool) :
    blend slow a = likelihood (exposure n) a := by
  funext v
  have hm : (1/2 : ℝ) ∈ speeds := by norm_num [speeds]
  classical
  rw [blend, slow, restrict_dirac, ite_eq_left hm, integral_dirac]
  rfl

theorem fair_eq (n : ℕ) : fair n = probeChannel (exposure n) 0 := by
  change fair n = ProbDist.pi (Y := fun _ : Fin n => Bool) (fun i => choice (exposure n i * 0))
  simp only [mul_zero, fair]

theorem direct_slow (n : ℕ) :
    (fair n).expect (direct slow) =
      meanCost volume (Icc (-1 : ℝ) 1) (fun x => x ^ 2) id (exposure n) 0 := by
  unfold direct mixedCost
  simp only [blend_slow, fair_eq]
  rfl

theorem latent_slow (n : ℕ) :
    (fair n).expect (latent slow) =
      meanCost volume box (fun w => w 0 ^ 2) (fun w => w 0 * w 1) (exposure n) 0 := by
  unfold latent mixedCost
  simp only [blend_slow, fair_eq]
  rfl

/-- Both upper orders are attained for one speed prior, the point mass
at 1/2. The prior on x and any latent amplitude remains uniform. -/
theorem mean_lower :
    ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∀ n, 4 ≤ logSize n →
      c / logSize n ≤ (fair n).expect (direct slow) ∧
      d / Real.log (logSize n) ≤ (fair n).expect (latent slow) := by
  have hx : HasLLCExponentsOn volume (Icc (-1 : ℝ) 1) (fun x => (id x - 0) ^ 2) (1/2) 1 := by
    simpa only [id, sub_zero] using ShiftedQuadratic.square_exponents
  obtain ⟨a, ha, _, _, he⟩ := mean_signal_bounds (f := id) (u := 0) (by norm_num) hx
    (by norm_num) measurableSet_Icc isCompact_Icc.measure_lt_top.ne measurable_id
    (fun _ hw => abs_le.mpr hw)
  obtain ⟨b, hb, _, _, hf⟩ := latent_mean_bounds
  refine ⟨a / 2, by positivity, b / 2, by positivity, fun n hl => ?_⟩
  have hd : ∀ i, |exposure n i| ≤ 1 := cumulative_bounded (by norm_num) n
  have hs : 2 + strength (exposure n) ≤ 2 * logSize n := by
    rw [exposure, strength_critical_cumulative]
    linarith [harmonic_upper n]
  have hp : 1 < 2 + strength (exposure n) := by linarith [strength_nonneg (exposure n)]
  rw [direct_slow, latent_slow, div_div, div_div]
  constructor
  · refine le_trans ?_ (by simpa [id] using (he (exposure n) hd).1 :
      a / (2 + strength (exposure n)) ≤ _)
    exact div_le_div_of_nonneg_left ha.le (zero_lt_one.trans hp) hs
  refine le_trans ?_ (hf (exposure n) hd).1
  apply div_le_div_of_nonneg_left hb.le (Real.log_pos hp)
  have hh := Real.log_le_log (zero_lt_one.trans hp)
    (show 2 + strength (exposure n) ≤ logSize n ^ 2 by nlinarith)
  simpa only [Real.log_pow, Nat.cast_ofNat] using hh

end Rati.SLT.DiscountProbe.Ages
