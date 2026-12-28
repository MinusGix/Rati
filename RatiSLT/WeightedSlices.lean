/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuadraticPosterior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Second moments for non-Gaussian envelopes

The square of an inverse quadratic is integrable against squared
reward after rescaling. A positive floor on a small quadratic sublevel
gives the reverse inequality. Neither requires an exponential profile.
-/

noncomputable section
namespace Rati.SLT.ShiftedQuadratic

open MeasureTheory Set

private abbrev U := Icc (-1 : ℝ) 1

private theorem rational_slice {t : ℝ} (ht : 0 < t) :
    (∫ x in U, x ^ 2 / (1 + t * x ^ 2) ^ 2) ≤ Real.pi * (Real.sqrt t ^ 3)⁻¹ := by
  let F x := Real.arctan (Real.sqrt t * x) / Real.sqrt t ^ 3
  let f x := 1 / (t * (1 + t * x ^ 2))
  have hf : Continuous f := by
    unfold f
    exact Continuous.div (g := fun x : ℝ => t * (1 + t * x ^ 2))
      continuous_const (by fun_prop) (fun x => by positivity)
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    have h := ((Real.hasDerivAt_arctan (Real.sqrt t * x)).comp x
      ((hasDerivAt_id' x).const_mul (Real.sqrt t))).div_const (Real.sqrt t ^ 3)
    convert h using 1
    · rfl
    unfold f
    rw [mul_pow, Real.sq_sqrt ht.le, pow_succ (Real.sqrt t) 2, Real.sq_sqrt ht.le]
    field_simp
  have he : (∫ x in U, f x) = F 1 - F (-1) := by
    rw [show U = Icc (-1 : ℝ) 1 by rfl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hf.intervalIntegrable _ _)
  have hi : Continuous (fun x : ℝ => x ^ 2 / (1 + t * x ^ 2) ^ 2) :=
    Continuous.div (g := fun x : ℝ => (1 + t * x ^ 2) ^ 2)
      (continuous_id'.pow 2) (by fun_prop) (fun x => by positivity)
  refine (setIntegral_mono_on hi.integrableOn_Icc hf.integrableOn_Icc
    measurableSet_Icc fun x _ => ?_).trans (he.le.trans ?_)
  · unfold f
    field_simp
    linarith
  · unfold F
    rw [← sub_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by
      linarith only [Real.arctan_lt_pi_div_two (Real.sqrt t * 1),
        Real.neg_pi_div_two_lt_arctan (Real.sqrt t * -1)]) (by positivity)

private theorem sublevel_slice {t ε c : ℝ} (ht : 2 ≤ t) (hε : 0 < ε) (hε' : ε ≤ 1)
    {F : ℝ → ℝ} (hF : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hf : ∀ x ∈ U, t * x ^ 2 ≤ ε → c ≤ F x) :
    c * (Real.sqrt ε ^ 3 / 3) * (Real.sqrt t ^ 3)⁻¹ ≤ ∫ x in U, x ^ 2 * F x := by
  have ht' : 0 < t := by linarith
  let r := Real.sqrt ε / Real.sqrt t
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity)).mpr
    (Real.sqrt_le_sqrt (by linarith))
  have hu : Icc 0 r ⊆ U := Icc_subset_Icc (by norm_num) hr'
  have he : (∫ x in Icc 0 r, c * x ^ 2) =
      c * (Real.sqrt ε ^ 3 / 3) * (Real.sqrt t ^ 3)⁻¹ := by
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr, integral_pow]
    norm_num
    unfold r
    ring
  have hi : Continuous (fun x => x ^ 2 * F x) := (continuous_id'.pow 2).mul hF
  rw [← he]
  refine (setIntegral_mono_on ((continuous_const.mul (continuous_id'.pow 2)).integrableOn_Icc)
    hi.integrableOn_Icc measurableSet_Icc fun x hx => ?_).trans
    (setIntegral_mono_set hi.integrableOn_Icc
      (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hn x))
      (Filter.Eventually.of_forall fun _ => @hu _))
  change c * x ^ 2 ≤ x ^ 2 * F x
  rw [mul_comm c]
  refine mul_le_mul_of_nonneg_left (hf x (hu hx) ?_) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) ht'.le).trans_eq ?_
  unfold r
  rw [div_pow, Real.sq_sqrt hε.le, Real.sq_sqrt ht'.le, mul_div_cancel₀ _ ht'.ne']

variable {T A : ℝ} (hT : 2 ≤ T) (hA : 0 ≤ A) (m : ℝ)

def weighted (T A m : ℝ) (z : ℝ × ℝ) :=
  z.1 ^ 2 / (1 + quad T A m z.2 * z.1 ^ 2) ^ 2

include hT hA

theorem continuous_weighted : Continuous (weighted T A m) := by
  have ht : 0 < T := by linarith
  exact Continuous.div (f := fun z : ℝ × ℝ => z.1 ^ 2)
    (g := fun z : ℝ × ℝ => (1 + quad T A m z.2 * z.1 ^ 2) ^ 2)
    (by fun_prop) (by unfold quad; fun_prop) (fun z => by unfold quad; positivity)

theorem weighted_upper :
    (∫ z in U ×ˢ U, weighted T A m z) ≤
      Real.pi * 256 * second (minimum T A m) A := by
  have lift := integrate_slices hT hA m 3 (continuous_weighted hT hA m)
  have ht : 0 < T := by linarith
  have hp := second_profile (ht.trans_le (minimum_ge hA T m)) hA (center_mem m)
  refine (lift.2 _ Real.pi_pos.le fun y _ => rational_slice
    (t := quad T A m y) (by unfold quad; positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left hp.2 (by positivity)).trans_eq (by ring)

theorem sublevel_lower {ε c : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hc : 0 ≤ c)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hn : ∀ z, 0 ≤ F z)
    (hf : ∀ z ∈ U ×ˢ U, quad T A m z.2 * z.1 ^ 2 ≤ ε → c ≤ F z) :
    c * (Real.sqrt ε ^ 3 / 12) * second (minimum T A m) A ≤
      ∫ z in U ×ˢ U, z.1 ^ 2 * F z := by
  have lift := integrate_slices hT hA m 3 ((continuous_fst.pow 2).mul hF)
  have ht : 0 < T := by linarith
  have hp := second_profile (ht.trans_le (minimum_ge hA T m)) hA (center_mem m)
  have he := mul_le_mul_of_nonneg_left hp.1 (show 0 ≤ c * (Real.sqrt ε ^ 3 / 3) by positivity)
  refine (le_of_eq ?_).trans (he.trans (lift.1 _ (by positivity) ?_))
  · ring
  intro y hy
  have hq : 2 ≤ quad T A m y := hT.trans
    (le_add_of_nonneg_right (mul_nonneg hA (sq_nonneg _)))
  exact sublevel_slice hq hε hε' (hF.comp (continuous_id'.prodMk continuous_const))
    (fun x => hn (x, y)) (fun x hx => hf (x, y) ⟨hx, hy⟩)

end Rati.SLT.ShiftedQuadratic
