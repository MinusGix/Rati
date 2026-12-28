/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogScaleFloor
import RatiSLT.SymmetricTilt
import RatiSLTExamples.SpeedDensity

/-!
# A data-independent lower bound at the critical endpoint

With uniform reward and speed priors, and speed interval [a, 1/2],
the posterior second moment is at least 1/18 for every possible
record of length n > 1. The true parameters play no role.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open MeasureTheory Set LogScale

variable {n : ℕ} {a T : ℝ}

theorem unit_kernel_bounds (hn : 1 ≤ n) (z : ℝ) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    1 / 2 * Real.exp (z * x) ≤ localKernel n z x ∧ localKernel n z x ≤ Real.exp (z * x) := by
  have hd : ∀ _ : Fin n, |unitScale n * x| ≤ 1 := by
    intro _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans
      (abs_decay_le_one (by norm_num) hn)
  have hl := divergence_bounds (d := fun _ : Fin n => unitScale n * x) hd
    (by norm_num : |(0 : ℝ)| ≤ 1) (by norm_num : |(1 : ℝ)| ≤ 1)
  rw [local_strength hn, sub_zero, one_pow, mul_one, mul_one] at hl
  change curvature * x ^ 2 ≤ loss n x ∧ loss n x ≤ x ^ 2 / 2 at hl
  rw [localKernel, max_eq_right hl.1]
  constructor
  · rw [sub_eq_add_neg, Real.exp_add, mul_comm ((1 : ℝ) / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (-loss n x), hl.2, (square_le x hx).2]
  · exact Real.exp_le_exp.mpr (sub_le_self _
      ((mul_nonneg curvature_pos.le (sq_nonneg x)).trans hl.1))

theorem ratio_floor (hn : 1 ≤ n) (hT : 0 < T) (z : ℝ) :
    1 / 18 ≤ (∫ t in 0..T, sectionMass (fun x => x ^ 2) (localKernel n z) t) /
      (∫ t in 0..T, sectionMass (fun _ => 1) (localKernel n z) t) := by
  have hc := continuous_localKernel n z
  have hp (x) : 0 ≤ localKernel n z x := (Real.exp_pos _).le
  obtain ⟨hp', hl⟩ := SymmetricTilt.perturbed_lower hc (by norm_num) (unit_kernel_bounds hn z)
  have he : sectionMass (fun _ => 1) (localKernel n z) 0 =
      ∫ x in Icc (-1 : ℝ) 1, localKernel n z x := by
    simp [sectionMass]
  have hq : 0 < 1 - Real.exp (-T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
  have hh := total_lower hc hp hT.le
  rw [he] at hh
  rw [le_div_iff₀ ((mul_pos hq hp').trans_le hh)]
  have ht := mixture_lower hc hp (even_two : Even (2 : ℕ)) hT.le
    (by norm_num : (1 : ℝ) / 2 / 3 ≤ 1) (by
      simpa only [sectionMass, Real.exp_zero, one_mul] using hl)
  push_cast at ht
  linarith only [ht]

theorem integralAt_constant (ha : a < 1 / 2) (hn : 1 < n) (g : ℝ → ℝ) (z c : ℝ) :
    integralAt a (fun _ => c) g n z =
      c * ∫ t in 0..cutoff a n, sectionMass g (localKernel n z) t := by
  have h : 0 ≤ cutoff a n := (mul_pos (log_n_pos hn) (sub_pos.mpr ha)).le
  have he (t : ℝ) : weight a (fun _ => c) n t * sectionMass g (localKernel n z) t =
      (Iic (cutoff a n)).indicator (fun u => c * sectionMass g (localKernel n z) u) t := by
    by_cases ht : t ∈ Iic (cutoff a n) <;> simp [weight, ht]
  unfold integralAt
  simp_rw [he]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, intervalIntegral.integral_of_le h, integral_const_mul]

theorem uniform_floor (ha : 0 ≤ a) (hb : a < 1 / 2) (hn : 1 < n) (b : Fin n → Bool) :
    1 / 18 ≤ squareCost (uniformSpeed hb) n b := by
  rw [squareCost, (uniform_critical ha hb).report_eq hn b (by fun_prop) square_le, reportAt,
    integralAt_constant hb hn, integralAt_constant hb hn,
    mul_div_mul_left _ _ (inv_pos.mpr (sub_pos.mpr hb)).ne']
  exact ratio_floor (by omega) (mul_pos (log_n_pos hn) (sub_pos.mpr hb)) _

end Rati.SLT.DiscountProbe.UnknownSpeed
