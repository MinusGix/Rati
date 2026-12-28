/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CalibrationScale
import RatiSLT.IntervalPosterior

/-!
# Squared error for each record in the learner's model

The penalty used to fit the center costs only a bounded factor. The
unpenalized posterior has a quadratic term from the Fisher information
and a linear term from any excess beyond the interval. The same
comparison works at both endpoints of the reward space.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

open BinaryRegression MeasureTheory Set

variable {ι : Type*} [Fintype ι] (d : ι → ℝ)

/-- Conditional squared error of a draw from the learner's posterior.
The uniform prior is normalized by the evidence. -/
def loss (a : ι → Bool) (u : ℝ) :=
  designCost volume (Icc (-1) 1) (fun x => (x - u) ^ 2) id d a

theorem loss_nonneg (a : ι → Bool) (u : ℝ) : 0 ≤ loss d a u :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (likelihood_pos _ _ _).le)
    (integral_nonneg fun _ => (likelihood_pos _ _ _).le)

theorem log_ratio_fit (a : ι → Bool) {x : ℝ} (hx : |x| ≤ 1) :
    let s := projection 0 d a
    let w := fit d s
    Real.log (likelihood d a x / likelihood d a w) =
      -(excess d s * |x - w|) + w * (x - w) - divergence d w x := by
  intro s w
  rw [likelihood_ratio, Real.log_exp, score_eq]
  have he : response d w = clipped d s := response_fit d s
  rw [he, add_mul, excess_product d s hx]

variable {d}

private theorem unit_lower (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool)
    {x : ℝ} (hx : |x| ≤ 1) (hr : |x - fit d (projection 0 d a)| ≤ width d (projection 0 d a)) :
    Real.exp (-3) ≤ likelihood d a x / likelihood d a (fit d (projection 0 d a)) := by
  let s := projection 0 d a
  let w := fit d s
  have hw := fit_mem d s
  have hp := precision_pos d s
  change |x - w| ≤ (precision d s)⁻¹ at hr
  rw [← one_div, le_div_iff₀ hp, mul_comm] at hr
  have he : excess d s * |x - w| ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (root_pos d).le)
      (abs_nonneg _)).trans hr
  have hq : size d * (x - w) ^ 2 ≤ 1 := by
    have h := (mul_le_mul_of_nonneg_right (root_le d s) (abs_nonneg _)).trans hr
    have h' := pow_le_pow_left₀ (mul_nonneg (root_pos _).le (abs_nonneg _)) h 2
    rwa [mul_pow, Real.sq_sqrt (size_pos d).le, sq_abs, one_pow] at h'
  have hw' : |w * (x - w)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hw.trans (precision_ge d s)) (abs_nonneg _)).trans hr
  have hv := (divergence_bounds hd hw hx).2
  rw [← Real.log_le_log_iff (Real.exp_pos _) (div_pos (likelihood_pos _ _ _)
    (likelihood_pos _ _ _)), Real.log_exp, log_ratio_fit d a hx]
  change -3 ≤ -(excess d s * |x - w|) + w * (x - w) - divergence d w x
  change divergence d w x ≤ strength d * (x - w) ^ 2 / 2 at hv
  unfold size at hq
  linarith only [he, (abs_le.mp hw').1, hq, hv, sq_nonneg (x - w)]

private theorem linear_upper (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool)
    {x : ℝ} (hx : |x| ≤ 1) :
    let s := projection 0 d a
    let w := fit d s
    Real.log (likelihood d a x / likelihood d a w) ≤
      5 - curvature * (precision d s * |x - w|) := by
  intro s w
  rw [log_ratio_fit d a hx]
  have hw : |w| ≤ 1 := fit_mem _ _
  have h : |x - w| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hw' : w * (x - w) ≤ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans h
  have ht := sq_nonneg (Real.sqrt (size d) * |x - w| - 1 / 2)
  rw [sub_sq, mul_pow, Real.sq_sqrt (size_pos d).le, sq_abs, size] at ht
  have hq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hq
  have hk := curvature_pos
  have ha := (divergence_bounds hd hw hx).1
  have he := mul_le_mul_of_nonneg_right curvature_le_half
    (mul_nonneg (excess_nonneg d s) (abs_nonneg (x - w)))
  change -(excess d s * |x - w|) + w * (x - w) - divergence d w x ≤ _
  rw [precision, size]
  linarith only [ha, hw', he, curvature_le_half, hk,
    mul_nonneg (excess_nonneg d s) (abs_nonneg (x - w)),
    mul_nonneg hk.le ht, mul_le_mul_of_nonneg_left hq hk.le]

private theorem poly_exp {z : ℝ} (hz : 0 ≤ z) :
    (1 + z) ^ 4 * Real.exp (5 - curvature * z) ≤
      (4 / curvature) ^ 4 * Real.exp 5 := by
  have hk := curvature_pos
  have h : 1 + z ≤ 4 / curvature * Real.exp (curvature * z / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    linarith only [Real.add_one_le_exp (curvature * z / 4), curvature_le_half]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 4)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- Uniform two-sided comparison on each individual action record. -/
theorem loss_bounds :
    ∃ l > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] (d : ι → ℝ),
      (∀ i, |d i| ≤ 1) → ∀ a u,
      let r := scale d (projection 0 d a) u ^ 2
      l * r ≤ loss d a u ∧ loss d a u ≤ b * r := by
  let c := Real.exp (-3)
  let C := (4 / curvature) ^ 4 * Real.exp 5
  have hc : 0 < c := Real.exp_pos _
  have hC : 0 < C := by unfold C; have := curvature_pos; positivity
  refine ⟨c / (32 * C * Real.pi), by positivity, C * Real.pi / c,
    by positivity, fun d hd a u => ?_⟩
  let s := projection 0 d a
  let w := fit d s
  let F x := likelihood d a x / likelihood d a w
  have hf : Continuous F := (continuous_likelihood _ _).div_const _
  have hn x : 0 ≤ F x := (div_pos (likelihood_pos _ _ _) (likelihood_pos _ _ _)).le
  have hu (x) (hx : x ∈ Icc (-1 : ℝ) 1) : (1 + precision d s * |x - w|) ^ 4 * F x ≤ C := by
    have he : F x ≤ Real.exp (5 - curvature * (precision d s * |x - w|)) := by
      unfold F
      rw [← Real.log_le_log_iff (div_pos (likelihood_pos _ _ _) (likelihood_pos _ _ _))
        (Real.exp_pos _), Real.log_exp]
      exact linear_upper hd a (abs_le.mpr hx)
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
      (poly_exp (mul_nonneg (precision_pos _ _).le (abs_nonneg _)))
  have ht := IntervalPosterior.posterior_bounds (fit_mem d s) (precision_ge d s)
    hc hC hf hn (fun _ hx hr => unit_lower hd a (abs_le.mpr hx) hr) hu u
  dsimp only [F] at ht
  simp only [div_eq_inv_mul (likelihood d a _) (likelihood d a w),
    posteriorMean_scale (inv_ne_zero (likelihood_pos d a w).ne')] at ht
  exact ht

end Rati.SLT.DiscountProbe.Calibration
