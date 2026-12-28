/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeExpectation
import RatiSLTExamples.Vanishing
import RatiSLTExamples.ProductRecovery

/-!
# Mean deployment costs in the discount experiment

Average the actual posterior cost over the random actions. A deterministic
comparison of coordinate and product loss controls the upper tail even
for the singular posterior. All constants are uniform in the finite design.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning SingularLearningTheory MeasureTheory ProbeRates
open scoped ENNReal

private theorem base_eq : base = fun w => w 0 ^ 2 * w 1 ^ 2 := rfl

private theorem base_volume :
    HasLLCExponentsOn volume box (fun w => (w 0 * w 1 - 0) ^ 2) (1/2) 2 := by
  simpa only [prior_zero, sub_zero, mul_pow, base_eq] using base_plain

private theorem volume_finite : volume box ≠ ⊤ :=
  prior_zero ▸ prior_finite (a := 0) le_rfl

theorem known_mean_bounds :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      let L := meanCost volume box (fun w => w 0 ^ 2) (fun w => w 0) d 0
      a / (2 + strength d) ≤ L ∧ L ≤ b / (2 + strength d) := by
  have h : HasLLCExponentsOn volume box (fun w => (w 0 - 0) ^ 2) ((0+1)/2) 1 := by
    simpa only [prior_zero, sub_zero] using xSq_exponents (a := 0) le_rfl
  simpa only [sub_zero] using mean_signal_bounds (f := fun w : W => w 0)
    (u := 0) (by norm_num) h (by norm_num) box_measurable volume_finite
    (by fun_prop) (fun _ hw => abs_coord_le hw 0)

/-- The product signal has the ordinary inverse-strength rate, despite
the logarithmic rate for the reward itself. -/
theorem product_mean_bounds :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      let L := meanCost volume box base (fun w => w 0 * w 1) d 0
      a / (2 + strength d) ≤ L ∧ L ≤ b / (2 + strength d) := by
  simpa only [sub_zero, mul_pow, base_eq] using
    mean_signal_bounds (f := fun w : W => w 0 * w 1)
    (u := 0) (by norm_num) base_volume (by norm_num) box_measurable volume_finite
    (by fun_prop) (fun _ hw => abs_prod_le hw)

/-- Turn a bound for expected squared product into one for the reward.
This works for any likelihood of the product and any finite data law. -/
theorem coordinate_mean_bound {I : Type*} [Fintype I] (p : ProbDist I ℝ)
    (F : I → ℝ → ℝ) (hF : ∀ x, Continuous (F x)) (hn : ∀ x v, 0 ≤ F x v)
    {b t : ℝ} (hb : 0 < b) (ht : 1 < t)
    (hs : p.expect (fun x => posteriorMean volume box base (fun w => F x (w 0 * w 1))) ≤
      b / t) :
    p.expect (fun x => posteriorMean volume box (fun w => w 0 ^ 2)
      (fun w => F x (w 0 * w 1))) ≤ (8 + 2*b) / Real.log t := by
  have ht₀ := zero_lt_one.trans ht
  have ht' : 1 < Real.sqrt t := by
    nlinarith [Real.sq_sqrt ht₀.le, Real.sqrt_nonneg t]
  have hr := zero_lt_one.trans ht'
  let δ := (Real.sqrt (Real.sqrt t))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1 := inv_lt_one_of_one_lt₀ (by
    nlinarith [Real.sq_sqrt hr.le, Real.sqrt_nonneg (Real.sqrt t)])
  have hlog : -Real.log δ = Real.log t / 4 := by
    unfold δ
    rw [Real.log_inv, Real.log_sqrt hr.le, Real.log_sqrt ht₀.le]
    ring
  have hsq : (δ ^ 2)⁻¹ = Real.sqrt t := by
    unfold δ
    rw [inv_pow, inv_inv, Real.sq_sqrt hr.le]
  have hc (x : I) := coordinate_cost_le (hF x) (hn x) hδ hδ'
  simp_rw [hlog, hsq, show 2 / (Real.log t / 4) = 8 / Real.log t by ring] at hc
  have he := p.expect_mono hc
  rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul] at he
  refine he.trans ?_
  rw [add_div]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hs hr.le).trans ?_)
  change Real.sqrt t * (b / t) ≤ 2 * b / Real.log t
  have hl := Real.log_le_sub_one_of_pos hr
  rw [Real.log_sqrt ht₀.le] at hl
  have hcmp : Real.sqrt t * Real.log t ≤ 2 * t := by
    nlinarith [Real.sq_sqrt ht₀.le, mul_le_mul_of_nonneg_left hl hr.le]
  rw [← mul_div_assoc, div_le_div_iff₀ ht₀ (Real.log_pos ht)]
  linarith only [mul_le_mul_of_nonneg_left hcmp hb.le]

private theorem coordinate_mean_upper {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) {b : ℝ} (hb : 0 < b)
    (hs : meanCost volume box base (fun w => w 0 * w 1) d 0 ≤ b / (2 + strength d)) :
    meanCost volume box (fun w => w 0 ^ 2) (fun w => w 0 * w 1) d 0 ≤
      (8 + 2*b) / Real.log (2 + strength d) := by
  let t := 2 + strength d
  have ht : 1 < t := by unfold t; have := strength_nonneg d; linarith
  exact coordinate_mean_bound (probeChannel d 0) (likelihood d) (continuous_likelihood d)
    (fun _ _ => (likelihood_pos _ _ _).le) hb ht hs

/-- Two-sided mean cost at every finite design, including the empty one. -/
theorem latent_mean_bounds :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      let L := meanCost volume box (fun w => w 0 ^ 2) (fun w => w 0 * w 1) d 0
      a / Real.log (2 + strength d) ≤ L ∧ L ≤ b / Real.log (2 + strength d) := by
  have hw : HasLLCExponentsOn (weightedPrior volume (fun w : W => w 0 ^ 2)) box
      (fun w => (w 0 * w 1 - 0) ^ 2) (1/2) 1 := by
    simpa only [prior_two, sub_zero, mul_pow, base_eq] using base_weighted
  obtain ⟨a, ha, hlo⟩ := meanCost_lower (f := fun w : W => w 0 * w 1) (u := 0)
    (by norm_num) base_volume hw box_measurable (by fun_prop) (fun _ _ => sq_nonneg _)
    (by fun_prop) (fun _ hw => abs_prod_le hw) volume_finite
    (prior_two ▸ prior_finite (a := 2) (by norm_num))
  obtain ⟨_, _, b, hb, hm⟩ := product_mean_bounds
  refine ⟨a, ha, 8 + 2*b, by positivity, ?_⟩
  intro I _ _ d hd
  refine ⟨?_, coordinate_mean_upper d hb (hm d hd).2⟩
  simpa only [sub_self, Real.rpow_zero, one_mul, show (1:ℝ) - 2 = -1 by norm_num,
    Real.rpow_neg_one, div_eq_mul_inv] using hlo d hd

/-- The original empirical posteriors now integrated over the fair
action sequence. One pair of constants suffices for both experiments. -/
theorem expected_costs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xs : ℕ → Ω → Bool}
    (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ D : Design, ∀ n : ℕ, (∀ i, |D n i| ≤ 1) →
      let t := 2 + strength (D n)
      let X := ∫ ω, knownCost D Xs n ω ∂P
      let Y := ∫ ω, latentCost D Xs n ω ∂P
      (a / t ≤ X ∧ X ≤ b / t) ∧ (a / Real.log t ≤ Y ∧ Y ≤ b / Real.log t) := by
  obtain ⟨a, ha, b, hb, hx⟩ := known_mean_bounds
  obtain ⟨a', ha', b', hb', hy⟩ := latent_mean_bounds
  refine ⟨min a a', lt_min ha ha', max b b', lt_max_of_lt_left hb, fun D n hd => ?_⟩
  have ht : 1 < 2 + strength (D n) := by have := strength_nonneg (D n); linarith
  have ht₀ := (zero_lt_one.trans ht).le
  have hl := (Real.log_pos ht).le
  have he (f : W → ℝ) := (fair_sample hiid D n).integral_joint
    (designCost volume box (fun w => w 0 ^ 2) f (D n))
  dsimp only [knownCost, latentCost]
  rw [he, he]
  exact ⟨⟨(div_le_div_of_nonneg_right (min_le_left _ _) ht₀).trans (hx _ hd).1,
      (hx _ hd).2.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht₀)⟩,
    ⟨(div_le_div_of_nonneg_right (min_le_right _ _) hl).trans (hy _ hd).1,
      (hy _ hd).2.trans (div_le_div_of_nonneg_right (le_max_right _ _) hl)⟩⟩

end Rati.SLT.DiscountProbe
