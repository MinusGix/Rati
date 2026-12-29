/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherKernel
import RatiSLT.PosteriorL1

/-! # Changing coordinates in an empirical posterior

In the new coordinates a fixed test of the original parameter
can move with the center and with the information. The identities
hold for arbitrary test functions and boundedness enters only in
the approximation step.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Fisher
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w x y z r b c : ℝ}
variable {D : Design} {A : (n : ℕ) → Fin n → Bool} {n : ℕ}
  {g f : ℝ → ℝ}
open ProbabilityTheory

def readout (d : ι → ℝ) (a : ι → Bool) (u x : ℝ) :=
  √(information d u) * (x - center d a u)

theorem point_readout (hi : 0 < information d u) (a : ι → Bool) (x : ℝ) :
    point d a u (readout d a u x) = x := by
  rw [point, readout, mul_div_cancel_left₀ _ (sqrt_pos.mpr hi).ne', add_sub_cancel]

theorem readout_point (hi : 0 < information d u) (a : ι → Bool) (z : ℝ) :
    readout d a u (point d a u z) = z := by
  rw [readout, point, add_sub_cancel_left, mul_div_cancel₀ _ (sqrt_pos.mpr hi).ne']

theorem readout_true (hi : 0 < information d u) (a : ι → Bool) :
    readout d a u u = -(score d u a / √(information d u)) := by
  rw [readout, center, sub_add_cancel_left, mul_neg, mul_div_assoc', neg_inj]
  have hp := sqrt_pos.mpr hi
  field_simp
  rw [sq_sqrt hi.le, mul_comm]

theorem kernel_integral (hi : 0 < information d u) (a : ι → Bool) (f g : ℝ → ℝ) :
    (∫ z, g z * kernel d a u f z) =
      √(information d u) * (∫ x in ProductModel.unitInterval,
        g (readout d a u x) * (f x * likelihood d a x)) / likelihood d a (center d a u) := by
  let F := ProductModel.unitInterval.indicator
    (fun x => g (readout d a u x) * (f x * likelihood d a x))
  let G := fun z => F (center d a u + z)
  have he (z : ℝ) : g z * kernel d a u f z =
      G ((√(information d u))⁻¹ * z) / likelihood d a (center d a u) := by
    change _ = F (center d a u + (√(information d u))⁻¹ * z) / _
    rw [← div_eq_inv_mul, ← point, kernel, ← mul_div_assoc]
    unfold F
    by_cases hz : point d a u z ∈ ProductModel.unitInterval
    · rw [indicator_of_mem hz, indicator_of_mem hz, readout_point hi]
    rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
  simp_rw [he]
  rw [integral_div, Measure.integral_comp_inv_mul_left, abs_of_pos (sqrt_pos.mpr hi),
    smul_eq_mul, show (∫ z, G z) = ∫ x, F x from integral_add_left_eq_self F _]
  unfold F
  rw [integral_indicator measurableSet_Icc]

theorem kernel_mass (hi : 0 < information d u) (a : ι → Bool) (f : ℝ → ℝ) :
    (∫ z, kernel d a u f z) =
      √(information d u) * (∫ x in ProductModel.unitInterval, f x * likelihood d a x) /
        likelihood d a (center d a u) := by
  simpa only [one_mul] using kernel_integral hi a f (fun _ => 1)

theorem posterior_kernel (hi : 0 < information d u) (a : ι → Bool) (f g : ℝ → ℝ) :
    posteriorMean volume ProductModel.unitInterval (g ∘ readout d a u)
      (fun x => f x * likelihood d a x) = posteriorMean volume univ g (kernel d a u f) := by
  simp only [posteriorMean, Measure.restrict_univ, Function.comp_apply]
  rw [kernel_integral hi, kernel_mass hi, div_div_div_cancel_right₀ (likelihood_pos _ _ _).ne',
    mul_div_mul_left _ _ (sqrt_pos.mpr hi).ne']

def target (b : ℝ) (z : ℝ) := b * LogScale.kernel 0 z

theorem target_nonneg (hb : 0 ≤ b) (z : ℝ) : 0 ≤ target b z :=
  mul_nonneg hb (exp_pos _).le

theorem target_integral (b : ℝ) (g : ℝ → ℝ) :
    (∫ z, g z * target b z) = b * Local.mass 0 * ∫ z, g z ∂gaussianReal 0 1 := by
  simp_rw [target, mul_left_comm (g _) b]
  rw [integral_const_mul, Local.kernel_integral_eq, ← mul_assoc]

theorem target_mass (b : ℝ) : (∫ z, target b z) = b * Local.mass 0 := by
  simpa using target_integral b (fun _ => 1)

theorem posterior_target (hb : 0 < b) (g : ℝ → ℝ) :
    posteriorMean volume univ g (target b) = ∫ z, g z ∂gaussianReal 0 1 := by
  simp only [posteriorMean, Measure.restrict_univ]
  rw [target_integral, target_mass, mul_div_cancel_left₀ _ (mul_pos hb (Local.mass_pos _)).ne']

end Rati.SLT.DiscountProbe.Fisher
