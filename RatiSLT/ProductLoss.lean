/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductOdds

/-!
# Signed reward is never identified in the symmetric product model

For any likelihood of the product the reward marginal is even. Its
posterior mean is exactly zero and its squared error about r equals
the second moment plus r².
-/

noncomputable section
namespace Rati.SLT.ProductModel

open MeasureTheory ScaleIdentity

variable {F : ℝ → ℝ}

theorem odd_moment (F : ℝ → ℝ) :
    (∫ x in unitInterval, x * slice F x) = 0 := by
  have hi := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (fun t => t * slice F t)
  simp only [slice_even, neg_mul, neg_neg, intervalIntegral.integral_neg] at hi
  rw [unitInterval, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)]
  linarith only [hi]

theorem latent_signed (F : ℝ → ℝ) : latent F id = 0 := by
  simp only [latent, id_eq, odd_moment, zero_div]

theorem latent_shift (hF : Continuous F) (r : ℝ) :
    latent F (fun x => (x - r) ^ 2) =
      latent F (fun x => x ^ 2) + r ^ 2 * latent F 1 := by
  have hi := continuous_slice hF
  have he (x : ℝ) : (x - r) ^ 2 * slice F x =
      x ^ 2 * slice F x + r ^ 2 * slice F x - 2 * r * (x * slice F x) := by ring
  have h₁ : IntegrableOn (fun x => x ^ 2 * slice F x) unitInterval :=
    ((continuous_id'.pow 2).mul hi).integrableOn_Icc
  have h₂ : IntegrableOn (fun x => r ^ 2 * slice F x) unitInterval :=
    (continuous_const.mul hi).integrableOn_Icc
  have h₃ : IntegrableOn (fun x => 2 * r * (x * slice F x)) unitInterval :=
    (continuous_const.mul (continuous_id'.mul hi)).integrableOn_Icc
  have h₄ : IntegrableOn (fun x => x ^ 2 * slice F x + r ^ 2 * slice F x) unitInterval :=
    h₁.add h₂
  simp only [latent, he, Pi.one_apply, one_mul]
  rw [integral_sub h₄ h₃, integral_add h₁ h₂,
    integral_const_mul, integral_const_mul, odd_moment]
  ring

theorem latent_error_eq (hF : Continuous F) (hf : ∀ x, 0 < F x) (r : ℝ) :
    latent F (fun x => (x - r) ^ 2) / latent F 1 = latentCost F + r ^ 2 := by
  rw [latent_shift hF, add_div, mul_div_cancel_right₀ _ (latent_pos hF hf).ne']
  rfl

end Rati.SLT.ProductModel
