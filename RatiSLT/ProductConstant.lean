/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductOdds

/-!
# Leading constants from a Bayes factor

Write T = log B. A small error in twice the factor gives a small
relative error in its reciprocal only when the factor is large.
Apply the lower bound a second time, at √B. On records with unusually
large direct loss, use the unit bound on the posterior reports.
-/

noncomputable section
namespace Rati.SLT.ProductModel

private theorem log_sq_le {B : ℝ} (hB : 1 ≤ B) :
    (Real.log B + 1) ^ 2 ≤ 16 * Real.sqrt B := by
  have hp := zero_lt_one.trans_le hB
  have ht := Real.log_nonneg hB
  have hu := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hp))
  rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hp.le] at hu
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log B + 1)
    (by linarith : Real.log B + 1 ≤ 4 * Real.sqrt (Real.sqrt B)) 2
  rwa [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg B), show (4 : ℝ) ^ 2 = 16 by norm_num] at he

/-- Apply to the latent cost with z=1 or to the direct-model probability
with z equal to twice the prior odds in favor of the direct model. -/
theorem reciprocal_error {B D K H y z : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hs : Real.log B / 2 - Real.sqrt B * D ≤ 2 * K)
    (hE : |2 * K - Real.log B| ≤ H) (hH : B * D ≤ H)
    (hm : 2 * K * y ≤ z) (hr : z - 2 * K * y ≤ D + z * y) :
    Real.log B * |Real.log B * y - z| ≤
      (20 * (1 + z) ^ 2) * (1 + H) := by
  have hp := zero_lt_one.trans_le hB
  have hT := Real.log_nonneg hB
  have hH' := (abs_nonneg _).trans hE
  have hTD := (mul_le_mul_of_nonneg_right
    ((Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)) hD).trans hH
  have h₁ := abs_le.mp hE
  rcases le_total (Real.sqrt B * D) 1 with hg | hg
  · have ht : Real.log B * y ≤ 2 * (1 + z) := by
      linarith only [mul_le_mul_of_nonneg_right hs hy, hm,
        (mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg B) hD) hy').trans hg]
    have hu : |Real.log B * y - z| ≤ D + (z + H) * y := by
      rw [abs_le]
      constructor
      · linarith only [mul_le_mul_of_nonneg_right h₁.2 hy, hr]
      · linarith only [mul_le_mul_of_nonneg_right h₁.1 hy, hD, mul_nonneg hz hy, hm]
    refine (mul_le_mul_of_nonneg_left hu hT).trans ?_
    have hi : z + H ≤ (1+z)*(1+H) := by nlinarith only [mul_nonneg hz hH']
    have he := mul_le_mul hi ht (mul_nonneg hT hy) (by positivity)
    have hh : H ≤ (1+z)^2 * (1+H) :=
      le_trans (le_add_of_nonneg_left zero_le_one)
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
    linarith only [hTD, he, hh, (by positivity : 0 ≤ (1+z)^2 * (1+H))]
  · have he : Real.sqrt B ≤ H := by
      have ht := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg B)
      rw [mul_one, ← mul_assoc, ← sq, Real.sq_sqrt hp.le] at ht
      exact ht.trans hH
    have hu : |Real.log B * y - z| ≤ (Real.log B + 1) * (1 + z) := by
      rw [abs_le]
      constructor <;> linarith only [mul_nonneg hT hy, mul_le_of_le_one_right hT hy',
        hz, hT, mul_nonneg hT hz]
    have ht := mul_le_mul (le_add_of_nonneg_right zero_le_one) hu (abs_nonneg _)
      (by positivity : 0 ≤ Real.log B + 1)
    refine ht.trans ?_
    have h₂ := (log_sq_le hB).trans (mul_le_mul_of_nonneg_left he (by norm_num))
    have h₃ := mul_le_mul h₂ (le_self_pow₀ (by linarith : 1 ≤ 1+z) (by decide : 2 ≠ 0))
      (by positivity : 0 ≤ 1+z) (by positivity)
    linarith only [h₃, sq_nonneg (1+z), mul_nonneg hH' (sq_nonneg (1+z))]

variable {B H ρ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hf : ∀ x, 0 < F x)
  (hB : 1 ≤ B) (he : |2 * factor F - Real.log B| ≤ H) (hh : B * directCost F ≤ H)

include hF hf hB

theorem half_lower :
    Real.log B / 2 - Real.sqrt B * directCost F ≤ 2 * factor F := by
  rw [← Real.log_sqrt (zero_le_one.trans hB)]
  exact factor_lower hF hf (Real.one_le_sqrt.mpr hB)

include he hh

theorem latent_error :
    Real.log B * |Real.log B * latentCost F - 1| ≤ 80 * (1 + H) := by
  have hd := directCost_nonneg (fun x => (hf x).le)
  have hl := latentCost_pos hF hf
  have h := factor_identity hF hf
  have ht := reciprocal_error hB hd zero_le_one hl.le (latentCost_lt_one hF hf).le
    (half_lower hF hf hB) he hh (by linarith) (by linarith)
  norm_num at ht
  exact ht

theorem prob_error (hρ : 0 < ρ) :
    Real.log B * |Real.log B * directProb ρ F - 2/ρ| ≤
      (20 * (1 + 2/ρ) ^ 2) * (1 + H) := by
  have hd := directCost_nonneg (fun x => (hf x).le)
  have hp := directProb_pos hF hf hρ.le
  have hk := factor_pos hF hf
  have hu : directProb ρ F ≤ 1 := by
    rw [prob_factor hF hf, div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hm : 2 * factor F * directProb ρ F = 2/ρ - 2/ρ * directProb ρ F := by
    rw [prob_factor hF hf]
    field_simp
    ring
  refine reciprocal_error hB hd (by positivity) hp.le hu
    (half_lower hF hf hB) he hh ?_ ?_
  · exact hm.le.trans (sub_le_self _ (by positivity))
  · linarith only [hm, hd]

def averageConstant (ρ : ℝ) := ρ / 2 * (20 * (1 + 2/ρ) ^ 2) + 16 * |1 - ρ / 2|

theorem average_error (hρ : 0 < ρ) :
    Real.log B * |Real.log B * rewardCost ρ 2 F - 1| ≤ averageConstant ρ * (1 + H) := by
  have hp := directProb_pos hF hf hρ.le
  have hk := factor_pos hF hf
  have hu : directProb ρ F ≤ 1 := by
    rw [prob_factor hF hf, div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hd := directCost_nonneg (fun x => (hf x).le)
  have ht := Real.log_nonneg hB
  have hi : Real.log B ^ 2 * directCost F ≤ 16 * (1 + H) := by
    have hl : Real.log B ^ 2 ≤ 16 * B := by
      have hs : Real.sqrt B ≤ B := by
        nlinarith [Real.sq_sqrt (zero_le_one.trans hB), Real.one_le_sqrt.mpr hB]
      linarith only [ht, log_sq_le hB, hs]
    linarith only [mul_le_mul_of_nonneg_right hl hd, hh]
  have hx : Real.log B * rewardCost ρ 2 F - 1 =
      ρ/2 * (Real.log B * directProb ρ F - 2/ρ) +
        (1-ρ/2) * (Real.log B * (directProb ρ F * directCost F)) := by
    rw [average_eq hF hf]
    field_simp
    ring
  rw [hx]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ρ/2), abs_mul (1-ρ/2),
    abs_of_nonneg (by positivity : 0 ≤ Real.log B * (directProb ρ F * directCost F)),
    mul_add, averageConstant, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_left_comm, mul_assoc (ρ/2)]
    exact mul_le_mul_of_nonneg_left (prob_error hF hf hB he hh hρ) (by positivity)
  · have h' : Real.log B ^ 2 * (directProb ρ F * directCost F) ≤ 16 * (1+H) :=
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd hu) (sq_nonneg _)).trans hi
    linarith only [mul_le_mul_of_nonneg_left h' (abs_nonneg (1-ρ/2))]

end Rati.SLT.ProductModel
