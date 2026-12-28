/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Averaging a rescaled likelihood

The integral of the difference between two even posterior moment
numerators, with suitable coefficients, depends only on the endpoint
scales. The likelihood need only be continuous. Differentiating the
integration limits produces two boundary terms that cancel.
-/

noncomputable section
namespace Rati.SLT.ScaleIdentity

open MeasureTheory Filter Set

private abbrev U := Icc (-1 : ℝ) 1

def slice (F : ℝ → ℝ) (x : ℝ) := ∫ y in U, F (x * y)

variable {F : ℝ → ℝ}

theorem continuous_slice (hF : Continuous F) : Continuous (slice F) := by
  have he : slice F = fun x => ∫ y in (-1 : ℝ)..1, F (x * y) := by
    ext x
    rw [slice, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x y => F (x * y)) (by unfold Function.uncurry; fun_prop) continuous_const

def primitive (F : ℝ → ℝ) (x : ℝ) := x * slice F x

theorem primitive_deriv (hF : Continuous F) (x : ℝ) :
    HasDerivAt (primitive F) (F x + F (-x)) x := by
  let J y := ∫ t in (0 : ℝ)..y, F t
  have he : primitive F = fun y => J y - J (-y) := by
    ext y
    unfold primitive slice J
    rw [show U = Icc (-1 : ℝ) 1 by rfl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.mul_integral_comp_mul_left, mul_neg_one, mul_one,
      sub_eq_add_neg, ← intervalIntegral.integral_symm 0 (-y), add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  have hd (y) : HasDerivAt J (F y) y := intervalIntegral.integral_hasDerivAt_right
    (hF.intervalIntegrable _ _) (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  rw [he]
  simpa [Function.comp_def] using (hd x).fun_sub ((hd (-x)).comp x (hasDerivAt_id' x).neg)

/-- Moment numerator at scale s, with Lebesgue reference measure. -/
def numerator (k : ℕ) (F : ℝ → ℝ) (s : ℝ) := ∫ x in U, x ^ k * F (s * x)

theorem continuous_numerator (hF : Continuous F) (k : ℕ) : Continuous (numerator k F) := by
  have he : numerator k F = fun s => ∫ x in (-1 : ℝ)..1, x ^ k * F (s * x) := by
    ext s
    rw [numerator, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun s x => x ^ k * F (s * x)) (by unfold Function.uncurry; fun_prop) continuous_const

theorem primitive_pow (k : ℕ) (s : ℝ) :
    primitive (fun x => x ^ k * F x) s = s ^ (k + 1) * numerator k F s := by
  unfold primitive slice numerator
  simp_rw [mul_pow, mul_assoc, integral_const_mul, pow_succ', mul_assoc]

theorem numerator_deriv (hF : Continuous F) {k : ℕ} (hk : Even k) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (numerator k F)
      ((F s + F (-s) - (k + 1 : ℝ) * numerator k F s) / s) s := by
  have hd := primitive_deriv (show Continuous (fun x => x ^ k * F x) by fun_prop) s
  have h := hd.div ((hasDerivAt_id' s).pow (k + 1)) (pow_ne_zero _ hs)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f :=
    fun t => primitive (fun x => x ^ k * F x) t / t ^ (k + 1)) ?_
  · convert! h using 1
    simp only [Pi.pow_apply, hk.neg_pow, primitive_pow, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, mul_one]
    rw [pow_succ]
    field_simp
  · filter_upwards [eventually_ne_nhds hs] with t ht
    rw [primitive_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]

theorem scale_deriv (hF : Continuous F) {k l : ℕ} (hk : Even k) (hl : Even l)
    {r : ℝ} (hr : 0 < r) (a : ℝ) :
    HasDerivAt (fun t : ℝ => numerator k F (r ^ (-t)) - numerator l F (r ^ (-t)))
      (Real.log r * ((k + 1 : ℝ) * numerator k F (r ^ (-a)) -
        (l + 1 : ℝ) * numerator l F (r ^ (-a)))) a := by
  have hs := (Real.rpow_pos_of_pos hr (-a)).ne'
  have hd : HasDerivAt (fun t : ℝ => r ^ (-t)) (Real.log r * -1 * r ^ (-a)) a :=
    HasDerivAt.const_rpow hr (hasDerivAt_id' a).neg
  convert! ((numerator_deriv hF hk hs).sub (numerator_deriv hF hl hs)).comp a hd using 1
  field_simp
  ring

/-- Exact endpoint formula for any two even powers. -/
theorem scale_integral (hF : Continuous F) {k l : ℕ} (hk : Even k) (hl : Even l)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    Real.log r * ((k + 1 : ℝ) * (∫ t in a..b, numerator k F (r ^ (-t))) -
      (l + 1 : ℝ) * (∫ t in a..b, numerator l F (r ^ (-t)))) =
    (numerator k F (r ^ (-b)) - numerator l F (r ^ (-b))) -
    (numerator k F (r ^ (-a)) - numerator l F (r ^ (-a))) := by
  have hc (j : ℕ) : Continuous (fun t : ℝ => numerator j F (r ^ (-t))) :=
    (continuous_numerator hF j).comp ((Real.continuous_const_rpow hr.ne').comp continuous_neg)
  have hp (j : ℕ) : Continuous (fun t : ℝ => (j + 1 : ℝ) * numerator j F (r ^ (-t))) :=
    continuous_const.mul (hc j)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => scale_deriv hF hk hl hr t)
    ((continuous_const.mul ((hp k).sub (hp l))).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((hp k).intervalIntegrable _ _) ((hp l).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  exact he

end Rati.SLT.ScaleIdentity
