/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorMoments

/-! # Lower bounds for even moments on every action record

Unlike an expected risk bound, the floor survives arbitrary selection
of the record. Pairing opposite rewards gives the sign of the score
term in a posterior integration by parts. Equality holds for the
uninformative design.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}

private theorem paired_sign (d : ι → ℝ) (a : ι → Bool) (x : ℝ) :
    0 ≤ score d 0 a * x * (likelihood d a x - likelihood d a (-x)) := by
  have hd : divergence d 0 (-x) = divergence d 0 x := by
    simp only [divergence, mul_zero, kl_choice, mul_neg, Real.cosh_neg]
  have h := likelihood_pos d a 0
  rw [← div_le_div_iff_of_pos_right h, zero_div, mul_div_assoc, sub_div, likelihood_ratio,
    likelihood_ratio, sub_zero, sub_zero, hd, mul_neg]
  rcases le_total 0 (score d 0 a * x) with hv | hv
  · exact mul_nonneg hv (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (sub_le_sub (neg_le_self hv) le_rfl)))
  exact mul_nonneg_of_nonpos_of_nonpos hv (sub_nonpos.mpr (Real.exp_le_exp.mpr
    (sub_le_sub (le_neg_self_iff.mpr hv) le_rfl)))

theorem signed_average {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ x, f (-x) = f x)
    (hp : ∀ x, |x| ≤ 1 → 0 ≤ f x) (d : ι → ℝ) (a : ι → Bool) :
    0 ≤ average d a (fun x => f x * (score d 0 a * x)) := by
  let g := fun x => f x * (score d 0 a * x) * likelihood d a x
  have hg : Continuous g := (hc.mul (by fun_prop)).mul (continuous_likelihood d a)
  have hm : (∫ x in ProductModel.unitInterval, g (-x)) =
      ∫ x in ProductModel.unitInterval, g x := by
    rw [ProductModel.unitInterval, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_neg, neg_neg]
  have hs : 0 ≤ ∫ x in ProductModel.unitInterval, g x + g (-x) := by
    refine setIntegral_nonneg measurableSet_Icc fun x hx => ?_
    unfold g
    rw [he, mul_neg, mul_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, mul_assoc]
    exact mul_nonneg (hp x (abs_le.mpr hx)) (paired_sign d a x)
  have hi : IntegrableOn g ProductModel.unitInterval := hg.integrableOn_Icc
  have hj : IntegrableOn (fun x => g (-x)) ProductModel.unitInterval :=
    (hg.comp continuous_neg).integrableOn_Icc
  rw [integral_add hi hj, hm] at hs
  refine div_nonneg (div_nonneg ?_ zero_le_two)
    (direct_pos (continuous_likelihood d a) (likelihood_pos d a)).le
  change 0 ≤ ∫ x in ProductModel.unitInterval, g x
  linarith only [hs]

private theorem score_floor (d : ι → ℝ) (a : ι → Bool) (x : ℝ) :
    score d 0 a * x - strength d * x ^ 2 ≤ score d x a * x := by
  have h := score_difference d a 0 x
  have h₁ := divergence_upper d 0 x
  have h₂ := divergence_upper d x 0
  rw [sub_zero] at h h₁
  rw [zero_sub, neg_sq] at h₂
  linarith only [h, h₁, h₂]

private theorem test_floor (d : ι → ℝ) (a : ι → Bool) (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    x ^ (2 * m) * (1 - x ^ 2) * (score d 0 a * x) -
      strength d * (x ^ (2*(m + 1)) - x ^ (2*(m + 2))) ≤
      (x ^ (2 * m + 1) - x ^ (2*(m + 1) + 1)) * score d x a := by
  have h₀ : 0 ≤ x ^ (2 * m) := by rw [pow_mul]; positivity
  have h₁ : x ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h := mul_le_mul_of_nonneg_left (score_floor d a x) (sub_nonneg.mpr h₁)
  simp only [Nat.mul_add, Nat.mul_one, pow_add, pow_one, show (2 : ℕ) * 2 = 4 by rfl]
  linarith only [mul_le_mul_of_nonneg_left h h₀]

/-- A recurrence dual to the upper moment estimate. No cap on the
probe sizes and no typicality assumption on the record. -/
theorem even_floor_refined (d : ι → ℝ) (a : ι → Bool) (m : ℕ) :
    ((2 * m + 1 : ℕ) : ℝ) * evenMoment d a m ≤
      (((2*(m + 1) + 1 : ℕ) : ℝ) + strength d) * evenMoment d a (m + 1) -
        strength d * evenMoment d a (m + 2) := by
  let g := fun x : ℝ => x ^ (2 * m + 1) - x ^ (2*(m + 1) + 1)
  let h := fun x : ℝ => ((2 * m + 1 : ℕ) : ℝ) * x ^ (2 * m) -
    ((2*(m + 1) + 1 : ℕ) : ℝ) * x ^ (2*(m + 1))
  let f := fun x : ℝ => x ^ (2 * m) * (1 - x ^ 2)
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have hs := stein d a hg hh fun x =>
    (hasDerivAt_pow (2 * m + 1) x).fun_sub (hasDerivAt_pow (2*(m + 1) + 1) x)
  have hn : g (-1) = 0 := by simp [g, pow_add, pow_mul]
  rw [show g 1 = 0 by simp [g], hn, zero_mul, zero_mul, sub_zero, zero_div, zero_div] at hs
  have hp := signed_average hf (by intro x; simp [f, pow_mul]) (by
    intro x hx
    have hx' : x ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
    unfold f
    rw [pow_mul]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hx')) d a
  have hu : Continuous (fun x => f x * (score d 0 a * x)) := by fun_prop
  have hv : Continuous (fun x : ℝ => strength d * (x ^ (2*(m + 1)) - x ^ (2*(m + 2)))) := by
    fun_prop
  let k := fun x => f x * (score d 0 a * x) - strength d * (x ^ (2*(m + 1)) - x ^ (2*(m + 2)))
  have hk : Continuous k := hu.sub hv
  have hl : average d a (fun x => h x + k x) ≤
      average d a (fun x => h x + g x * score d x a) :=
    average_mono d a (hh.add hk) (hh.add (hg.mul (continuous_score d a)))
      fun x hx => add_le_add le_rfl (test_floor d a m hx)
  rw [hs, average_add _ _ hh hk] at hl
  unfold k at hl
  rw [average_sub _ _ hu hv, average_mul d a (strength d)] at hl
  rw [average_sub _ _ (g := fun x => x ^ (2*(m + 1))) (by fun_prop) (by fun_prop)] at hl
  unfold h at hl
  rw [average_sub _ _ (by fun_prop) (by fun_prop), average_mul, average_mul] at hl
  unfold evenMoment
  linarith only [hl, hp]

theorem even_floor (d : ι → ℝ) (a : ι → Bool) (m : ℕ) :
    ((2 * m + 1 : ℕ) : ℝ) * evenMoment d a m ≤
      (((2*(m + 1) + 1 : ℕ) : ℝ) + strength d) * evenMoment d a (m + 1) :=
  (even_floor_refined d a m).trans
    (sub_le_self _ (mul_nonneg (strength_nonneg d) (even_nonneg _ _ _)))

theorem direct_floor (d : ι → ℝ) (a : ι → Bool) :
    1 ≤ (3 + strength d) * directCost (likelihood d a) := by
  have h := even_floor d a 0
  rw [even_zero] at h
  norm_num at h
  exact h

/-- On every sufficiently informative record the critical price 1/t
is strictly below the direct cost. -/
theorem direct_strict (d : ι → ℝ) (a : ι → Bool) (hd : 5 / 2 < strength d) :
    1 < time d * directCost (likelihood d a) := by
  have h₀ := even_floor_refined d a 0
  have h₁ := even_floor d a 1
  rw [even_zero] at h₀
  norm_num at h₀ h₁
  have hs := strength_nonneg d
  have hp : 0 < evenMoment d a 1 :=
    pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (direct_floor d a))
      (add_nonneg (by norm_num) hs)
  have he : evenMoment d a 1 < strength d * evenMoment d a 2 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 5 + strength d by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h₁ hs, mul_lt_mul_of_pos_right hd hp]
  change 1 < (2 + strength d) * evenMoment d a 1
  linarith only [h₀, he]

end Rati.SLT.DiscountProbe.Local
