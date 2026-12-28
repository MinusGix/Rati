/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCalculus
import RatiSLT.LocalPosterior

/-! # Integration by parts under the direct probe posterior

The boundary term is kept explicit. Test functions that vanish at
both endpoints give identities, and outward pointing tests give
moment bounds on every record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {g h : ℝ → ℝ} {x : ℝ}

def average (d : ι → ℝ) (a : ι → Bool) (g : ℝ → ℝ) :=
  direct (likelihood d a) g / direct (likelihood d a) 1

private theorem integrable (d : ι → ℝ) (a : ι → Bool) (hg : Continuous g) :
    IntegrableOn (fun x => g x * likelihood d a x) ProductModel.unitInterval :=
  (hg.mul (continuous_likelihood d a)).integrableOn_Icc

theorem average_const (d : ι → ℝ) (a : ι → Bool) (c : ℝ) :
    average d a (fun _ => c) = c := by
  have hp := direct_pos (continuous_likelihood d a) (likelihood_pos d a)
  rw [average, div_eq_iff hp.ne']
  simp only [direct, integral_const_mul, Pi.one_apply, one_mul, mul_div_assoc]

theorem average_mul (d : ι → ℝ) (a : ι → Bool) (c : ℝ) (g : ℝ → ℝ) :
    average d a (fun x => c * g x) = c * average d a g := by
  simp only [average, direct, mul_assoc, integral_const_mul, mul_div_assoc]

theorem average_add (d : ι → ℝ) (a : ι → Bool) (hg : Continuous g) (hh : Continuous h) :
    average d a (fun x => g x + h x) = average d a g + average d a h := by
  simp only [average, direct, add_mul, integral_add (integrable d a hg) (integrable d a hh),
    add_div]

theorem average_sub (d : ι → ℝ) (a : ι → Bool) (hg : Continuous g) (hh : Continuous h) :
    average d a (fun x => g x - h x) = average d a g - average d a h := by
  simp only [average, direct, sub_mul, integral_sub (integrable d a hg) (integrable d a hh),
    sub_div]

theorem average_mono (d : ι → ℝ) (a : ι → Bool) (hg : Continuous g) (hh : Continuous h)
    (he : ∀ x, |x| ≤ 1 → g x ≤ h x) : average d a g ≤ average d a h := by
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ zero_le_two)
    (direct_pos (continuous_likelihood d a) (likelihood_pos d a)).le
  exact setIntegral_mono_on (integrable d a hg) (integrable d a hh) measurableSet_Icc
    fun x hx => mul_le_mul_of_nonneg_right (he x (abs_le.mpr hx)) (likelihood_pos _ _ _).le

theorem average_abs (d : ι → ℝ) (a : ι → Bool) (g : ℝ → ℝ) :
    |average d a g| ≤ average d a (fun x => |g x|) := by
  rw [average, average, abs_div, abs_of_pos (direct_pos (continuous_likelihood d a)
    (likelihood_pos d a))]
  refine div_le_div_of_nonneg_right ?_ (direct_pos (continuous_likelihood d a)
    (likelihood_pos d a)).le
  rw [direct, direct, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (likelihood_pos d a _)]

theorem stein (d : ι → ℝ) (a : ι → Bool) (hg : Continuous g) (hh : Continuous h)
    (hd : ∀ x, HasDerivAt g (h x) x) :
    average d a (fun x => h x + g x * score d x a) =
      (g 1 * likelihood d a 1 - g (-1) * likelihood d a (-1)) / 2 /
        direct (likelihood d a) 1 := by
  have he (x) : HasDerivAt (fun y => g y * likelihood d a y)
      ((h x + g x * score d x a) * likelihood d a x) x := by
    convert (hd x).mul (hasDerivAt_likelihood d a x) using 1
    ring
  have hi := ((hh.add (hg.mul (continuous_score d a))).mul (continuous_likelihood d a))
  rw [average, direct, ProductModel.unitInterval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x) (hi.intervalIntegrable _ _)]

end Rati.SLT.DiscountProbe.Local
