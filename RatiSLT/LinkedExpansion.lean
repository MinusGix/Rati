/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SingleCollision
import RatiSLT.ScoreRemainder

/-! # Recovering a mean by measurements at two comparable scales

In the response of one sign the leading nonlinear term depends
on a hidden third moment. The responses at half and twice the
mismatch allow eliminating that term.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open TwoReports Real
variable {d : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ}
open Local

theorem tanh_fifth (x : ℝ) : |tanh x - (x - x ^ 3 / 3)| ≤ 2 * |x| ^ 5 := by
  have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => tanh z - (z - z ^ 3 / 3))
    (f' := fun z => (cosh z ^ 2)⁻¹ - (1 - (3 : ℝ) * z ^ 2 * 1 / 3))
    (C := 2 * |x| ^ 4)
    (fun z _ => ((deriv_tanh z).sub ((hasDerivAt_id' z).sub
      (((hasDerivAt_id' z).pow 3).div_const 3))).hasDerivWithinAt)
    (fun z hz => by
      have hl := abs_le.mpr hz
      rw [Real.norm_eq_abs, ← tanh_sech]
      rw [show 1 - tanh z ^ 2 - (1 - 3 * z ^ 2 * 1 / 3) =
          (z - tanh z) * (z + tanh z) by ring, abs_mul]
      have he : |z - tanh z| ≤ |x| ^ 3 := by
        rw [abs_sub_comm]
        refine (tanh_cubic z).trans ?_
        rw [← sq_abs, pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hl 2) hl (abs_nonneg _) (sq_nonneg _)
      have hh : |z + tanh z| ≤ 2 * |x| :=
        (abs_add_le _ _).trans (by linarith only [hl, tanh_abs_le z])
      exact (mul_le_mul he hh (abs_nonneg _) (by positivity)).trans_eq (by ring))
    (abs_le.mp (show |(0 : ℝ)| ≤ |x| by simp)) (abs_le.mp (le_refl |x|))
  simpa only [tanh_zero, zero_pow (by decide : 3 ≠ 0), zero_div, sub_zero, Real.norm_eq_abs,
    pow_succ, mul_assoc] using h

theorem responseGap_lower (hd : 0 < d) (hu : d ≤ 1) : d ^ 2 / 32 ≤ responseGap d := by
  have hh := (abs_le.mp (tanh_cubic (d / 2))).1
  rw [abs_of_pos (half_pos hd)] at hh
  have hl : d / 4 ≤ tanh (d / 2) := by
    have hx : d ^ 2 ≤ 1 := pow_le_one₀ hd.le hu
    linarith only [hh, hd, mul_le_mul_of_nonneg_right hx hd.le]
  unfold responseGap
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ d / 4) hl 2]

theorem linked_cubic (hd : 0 ≤ d) (μ : Population) :
    |linkedMoment d 1 μ - (d * moment 1 μ - d ^ 3 / 3 * moment 3 μ)| ≤ 2 * d ^ 5 := by
  let f (x : Signal) := d * power 1 x - d ^ 3 / 3 * power 3 x
  have h₁ := (power_integrable 1 μ).const_mul d
  have h₃ := (power_integrable 3 μ).const_mul (d ^ 3 / 3)
  have he : d * moment 1 μ - d ^ 3 / 3 * moment 3 μ = ∫ x, f x ∂(μ : Measure Signal) := by
    unfold f
    rw [integral_sub h₁ h₃, integral_const_mul, integral_const_mul]
    rfl
  have hi : Integrable f (μ : Measure Signal) := h₁.sub h₃
  rw [linkedMoment, he, ← integral_sub (linked_integrable d 1 μ) hi, ← Real.norm_eq_abs]
  have h (x : Signal) : ‖tanh (d * x.val) ^ 1 - f x‖ ≤ 2 * d ^ 5 := by
    rw [Real.norm_eq_abs, pow_one, show f x = d * x.val - (d * x.val) ^ 3 / 3 by
      simp only [f, power, pow_one]; ring]
    refine (tanh_fifth _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) ?_ 5) zero_le_two)
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_of_le_one_right hd (signal_bound x)
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure Signal)) (.of_forall h)

theorem two_scale_signal (hd : 0 < d) (μ : Population) :
    |64 * linkedMoment (d / 2) 1 μ - linkedMoment (2 * d) 1 μ - 30 * d * moment 1 μ| ≤
      68 * d ^ 5 := by
  have h := abs_le.mp (linked_cubic (show 0 ≤ d / 2 by positivity) μ)
  have h' := abs_le.mp (linked_cubic (show 0 ≤ 2 * d by positivity) μ)
  apply abs_le.mpr
  constructor <;> linarith only [h.1, h.2, h'.1, h'.2]

theorem two_scale_bound (hd : 0 < d)
    (hl : |linkedMoment (d / 2) 1 μ - linkedMoment (d / 2) 1 ν| ≤ d ^ 5)
    (hu : |linkedMoment (2 * d) 1 μ - linkedMoment (2 * d) 1 ν| ≤ d ^ 5) :
    |moment 1 μ - moment 1 ν| ≤ 7 * d ^ 4 := by
  have h₁ := abs_le.mp (two_scale_signal hd μ)
  have h₂ := abs_le.mp (two_scale_signal hd ν)
  apply le_of_mul_le_mul_left _ hd
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, (abs_le.mp hl).1,
    (abs_le.mp hl).2, (abs_le.mp hu).1, (abs_le.mp hu).2, pow_pos hd 5]

end Rati.SLT.DiscountProbe.FreshPanel
