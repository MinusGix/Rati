/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductProbe

/-!
# Product evidence and the two posterior costs

At any observation the latent-to-direct Bayes factor times the latent
posterior cost is exactly half of one minus the direct cost. This is
a finite identity. The likelihood can already incorporate other hidden
parameters and the signal need not be near zero.
-/

noncomputable section
namespace Rati.SLT.ProductModel

open MeasureTheory ScaleIdentity

def factor (F : ℝ → ℝ) := latent F 1 / direct F 1

def directCost (F : ℝ → ℝ) := direct F (fun x => x ^ 2) / direct F 1

def latentCost (F : ℝ → ℝ) := latent F (fun x => x ^ 2) / latent F 1

variable {F : ℝ → ℝ} {ρ : ℝ}

theorem directCost_eq (F : ℝ → ℝ) :
    directCost F = posteriorMean volume unitInterval (fun x => x ^ 2) F := by
  simp only [directCost, direct, Pi.one_apply, one_mul, posteriorMean,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem latentCost_eq (F : ℝ → ℝ) :
    latentCost F = posteriorMean volume unitInterval (fun x => x ^ 2) (slice F) := by
  simp only [latentCost, latent, Pi.one_apply, one_mul, posteriorMean,
    div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]

theorem square_identity (hF : Continuous F) :
    direct F (fun x => x ^ 2) + 2 * latent F (fun x => x ^ 2) = direct F 1 := by
  simpa only [Real.rpow_two, sq_abs] using moment_identity (by norm_num : (0 : ℝ) ≤ 2) hF

theorem directCost_nonneg (hf : ∀ x, 0 ≤ F x) : 0 ≤ directCost F := by
  rw [directCost_eq]
  exact div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hf x))
    (integral_nonneg hf)

theorem latentCost_nonneg (hf : ∀ x, 0 ≤ F x) : 0 ≤ latentCost F := by
  rw [latentCost_eq]
  have h (x) : 0 ≤ slice F x := integral_nonneg fun _ => hf _
  exact div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (h x))
    (integral_nonneg h)

variable (hF : Continuous F) (hf : ∀ x, 0 < F x)
include hF hf

theorem factor_pos : 0 < factor F := div_pos (latent_pos hF hf) (direct_pos hF hf)

theorem latentCost_pos : 0 < latentCost F := by
  have he := latent_power_pos (by norm_num : (0 : ℝ) ≤ 2) hF hf
  simp only [Real.rpow_two, sq_abs] at he
  exact div_pos he (latent_pos hF hf)

theorem factor_identity :
    2 * factor F * latentCost F = 1 - directCost F := by
  have h₁ := direct_pos hF hf
  have h₂ := latent_pos hF hf
  rw [factor, directCost, latentCost]
  field_simp
  linarith only [square_identity hF]

theorem directCost_lt_one : directCost F < 1 :=
  sub_pos.mp ((factor_identity hF hf) ▸
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (factor_pos hF hf)) (latentCost_pos hF hf))

theorem latentCost_lt_one : latentCost F < 1 := by
  have h₁ := latent_pos hF hf
  have hs (x) : 0 < slice F x := by
    have hd := direct_pos (F := fun y => F (x*y)) (by fun_prop) (fun _ => hf _)
    simp only [direct, Pi.one_apply, one_mul] at hd
    unfold slice
    linarith only [hd]
  have hc := continuous_slice hF
  rw [latentCost, div_lt_one h₁, latent, latent, div_lt_div_iff_of_pos_right (by norm_num)]
  simp only [Pi.one_apply, one_mul]
  refine SymmetricTilt.integral_strict ((continuous_id'.pow 2).mul hc) hc ?_ ?_
  · intro x hx
    exact mul_le_of_le_one_left (hs x).le (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2)
  · exact ⟨0, by norm_num, by simpa using hs 0⟩

theorem prob_factor (ρ : ℝ) : directProb ρ F = 1 / (1 + ρ * factor F) := by
  have hp := direct_pos hF hf
  rw [directProb_eq, factor, ← mul_div_assoc, one_add_div hp.ne', one_div, inv_div]

theorem directProb_pos (hρ : 0 ≤ ρ) : 0 < directProb ρ F := by
  rw [prob_factor hF hf]
  have := factor_pos hF hf
  positivity

theorem average_eq (ρ : ℝ) : rewardCost ρ 2 F =
    directProb ρ F * (directCost F + ρ / 2 * (1 - directCost F)) := by
  have hp := direct_pos hF hf
  rw [rewardCost_eq, directProb_eq, directCost]
  simp only [Real.rpow_two, sq_abs]
  rw [div_mul_eq_mul_div]
  congr 1
  field_simp
  linarith only [congrArg (ρ * ·) (square_identity hF)]

theorem factor_lower {B : ℝ} (hB : 1 ≤ B) :
    Real.log B - B * directCost F ≤ 2 * factor F := by
  have hp := direct_pos hF hf
  have h := scale_lower hF (fun _ => (hf _).le) hB
  rw [directCost, factor]
  field_simp
  linarith only [h]

end Rati.SLT.ProductModel
