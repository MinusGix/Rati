/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Calibration

/-!
# Locations and widths at the edge of the reward interval

The inverse width is the sum of the usual square-root information
and the excess signed statistic beyond the fitted range. A perturbation
on the noise scale only changes the total error by a bounded factor.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

variable {ι : Type*} [Fintype ι] (d : ι → ℝ)

/-- Inverse width, allowing a one-sided linear boundary term. -/
def precision (s : ℝ) := Real.sqrt (size d) + excess d s

def width (s : ℝ) := (precision d s)⁻¹

/-- Distance to a target plus width of the posterior. -/
def scale (s u : ℝ) := |fit d s - u| + width d s

theorem root_ge : 1 ≤ Real.sqrt (size d) := by
  simpa using Real.sqrt_le_sqrt (size_ge d)

theorem root_pos : 0 < Real.sqrt (size d) := zero_lt_one.trans_le (root_ge _)

theorem root_le (s : ℝ) : Real.sqrt (size d) ≤ precision d s :=
  le_add_of_nonneg_right (excess_nonneg d s)

theorem precision_ge (s : ℝ) : 1 ≤ precision d s := (root_ge d).trans (root_le _ _)

theorem precision_pos (s : ℝ) : 0 < precision d s := zero_lt_one.trans_le (precision_ge _ _)

theorem width_pos (s : ℝ) : 0 < width d s := inv_pos.mpr (precision_pos _ _)

theorem width_le (s : ℝ) : width d s ≤ 1 := inv_le_one_of_one_le₀ (precision_ge d s)

theorem width_le_root (s : ℝ) : width d s ≤ (Real.sqrt (size d))⁻¹ :=
  inv_anti₀ (root_pos d) (root_le d s)

theorem scale_pos (s u : ℝ) : 0 < scale d s u := add_pos_of_nonneg_of_pos
  (abs_nonneg _) (width_pos _ _)

theorem width_le_scale (s u : ℝ) : width d s ≤ scale d s u :=
  le_add_of_nonneg_left (abs_nonneg _)

theorem distance_le_scale (s u : ℝ) : |fit d s - u| ≤ scale d s u :=
  le_add_of_nonneg_right (width_pos _ _).le

variable {d}

theorem fit_difference (hd : ∀ i, |d i| ≤ 1) (t s : ℝ) :
    2 * curvature * size d * |fit d t - fit d s| ≤ |t - s| := by
  have hl := (response_abs hd (fit_mem d s) (fit_mem d t)).1
  rw [response_fit, response_fit] at hl
  exact hl.trans (clipped_lipschitz d t s)

private theorem factor_bound (b z : ℝ) :
    (b + z) * z ≤ 2 * (b ^ 2 + z ^ 2) ∧ (b + z) * b ≤ 2 * (b ^ 2 + z ^ 2) := by
  constructor <;> nlinarith only [sq_nonneg (b - z), sq_nonneg b, sq_nonneg z]

theorem location_change (hd : ∀ i, |d i| ≤ 1) (t s : ℝ) :
    |fit d t - fit d s| ≤ curvature⁻¹ * (1 + (t - s) ^ 2 / size d) * width d s := by
  have hk := curvature_pos
  have ha := size_pos d
  have hp := precision_pos d s
  by_cases he : fit d s = fit d t
  · rw [he, sub_self, abs_zero, width]
    positivity
  have h : precision d s ≤ Real.sqrt (size d) + |t - s| := by
    rw [abs_sub_comm t]
    exact add_le_add_right (excess_le_of_fit_ne d he) _
  have h₁ := mul_le_mul_of_nonneg_left (fit_difference hd t s) hp.le
  have h₂ := (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
    (factor_bound (Real.sqrt (size d)) |t - s|).1
  rw [Real.sq_sqrt ha.le, sq_abs] at h₂
  rw [width]
  field_simp
  linarith only [h₁, h₂]

variable (d)

theorem width_change (t s : ℝ) : width d t ≤ 2 * (1 + (t - s) ^ 2 / size d) * width d s := by
  have ha := size_pos d
  have hp := precision_pos d s
  have ht := precision_pos d t
  have hb := root_pos d
  have hs : precision d s ≤ precision d t + |t - s| := by
    have he := (abs_le.mp (excess_lipschitz d t s)).1
    unfold precision
    linarith only [he]
  have h₁ := (factor_bound (Real.sqrt (size d)) |t - s|).2
  rw [Real.sq_sqrt ha.le, sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (root_le d t) (abs_nonneg (t - s))
  have h₃ : Real.sqrt (size d) * |t - s| ≤ size d + 2 * (t - s) ^ 2 := by
    linarith only [h₁, Real.sq_sqrt ha.le]
  have h₄ := mul_le_mul_of_nonneg_left h₃ ht.le
  have h₅ := mul_le_mul_of_nonneg_left h₂ hb.le
  rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, ← sq, Real.sq_sqrt ha.le] at h₅
  unfold width
  field_simp
  linarith only [h₄, h₅, mul_le_mul_of_nonneg_right hs ha.le]

variable {d}

/-- A deterministic comparison. Squaring this bound needs only a
fourth moment of the centered score. -/
theorem scale_change (hd : ∀ i, |d i| ≤ 1) (t s u : ℝ) :
    scale d t u ≤ (2 + curvature⁻¹) * (1 + (t - s) ^ 2 / size d) * scale d s u := by
  have h₁ := (abs_sub_le (fit d t) (fit d s) u).trans
    (add_le_add_left (location_change hd t s) _)
  have hp := size_pos d
  have hk := curvature_pos
  have h₂ : 1 ≤ (2 + curvature⁻¹) * (1 + (t - s) ^ 2 / size d) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [inv_pos.mpr hk])
      (le_add_of_nonneg_right (by positivity))
  unfold scale
  linarith only [h₁, width_change d t s, mul_le_mul_of_nonneg_right h₂
    (abs_nonneg (fit d s - u))]

end Rati.SLT.DiscountProbe.Calibration
