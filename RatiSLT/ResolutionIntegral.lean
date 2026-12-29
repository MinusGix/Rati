/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AverageAction

/-! # Integrating the error of a decision near a cutoff

A bounded error with an inverse-square tail has finite
integral on the resolution scale. This estimate does not
introduce a logarithm.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool}

theorem tail_fraction {e d : ℝ} (hd : 0 ≤ d) (he : e ∈ Icc (0 : ℝ) 1)
    (hh : e * d ^ 2 ≤ a) :
    e ≤ 2 * (1 + a) / (1 + d) ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [he.2, hh, mul_nonneg he.1 (sq_nonneg (1 - d))]

theorem reciprocal_integral (ht : 0 ≤ t) (hT : 0 < T)
    (g : ℝ → ℝ) (hg : Continuous g)
    (hh : ∀ y ∈ Icc (0 : ℝ) t, g y ∈ Icc (0 : ℝ) 1)
    (he : ∀ y ∈ Icc (0 : ℝ) t, g y * (T * (t - y)) ^ 2 ≤ a) (ha : 0 ≤ a) :
    T * (∫ y in (0 : ℝ)..t, g y) ≤ 2 * (1 + a) := by
  let r y := 1 + T * (t - y)
  let F y := 2 * (1 + a) / r y
  let G y := T * (2 * (1 + a) / r y ^ 2)
  have hr (y : ℝ) (hy : y ∈ uIcc (0 : ℝ) t) : 0 < r y := by
    rw [uIcc_of_le ht] at hy
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hT.le (sub_nonneg.mpr hy.2))
  have hd (y : ℝ) (hy : y ∈ uIcc (0 : ℝ) t) : HasDerivAt F (G y) y := by
    have hd' : HasDerivAt r (-T) y := by
      simpa [r] using ((((hasDerivAt_id' y).const_sub t).const_mul T).const_add 1)
    unfold F G
    simp only [div_eq_mul_inv]
    convert (hd'.inv (hr y hy).ne').const_mul (2 * (1 + a)) using 1
    ring
  have hi : IntervalIntegrable G volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (continuousOn_const.div
      ((show Continuous r by unfold r; fun_prop).continuousOn.pow 2)
      (fun y hy => pow_ne_zero 2 (hr y hy).ne'))
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on ht
    ((continuous_const.mul hg).intervalIntegrable _ _) hi ?_).trans ?_
  · intro y hy
    exact mul_le_mul_of_nonneg_left
      (tail_fraction (mul_nonneg hT.le (sub_nonneg.mpr hy.2)) (hh y hy) (he y hy)) hT.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hh' : 0 ≤ F 0 := by unfold F r; rw [sub_zero]; positivity
  exact (sub_le_self _ hh').trans_eq (by simp [F, r])

end Rati.SLT.Switch
