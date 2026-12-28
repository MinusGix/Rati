/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductOdds

/-!
# Odds that change with the experiment

For any nonnegative odds ρ of latent to direct and any comparison T ≥ 1,
put a = ρ/(2+ρT). Model probabilities can be compared to 1-aT, and the
model-averaged reward cost can be compared to a. A single decomposition
keeps the error small even as a vanishes.
-/

noncomputable section
namespace Rati.SLT.ProductModel

def price (ρ T : ℝ) := ρ / (2 + ρ * T)

def share (ρ T : ℝ) := 2 / (2 + ρ * T)

variable {F : ℝ → ℝ} {ρ T : ℝ}

theorem price_mem (hρ : 0 ≤ ρ) (ht : 1 ≤ T) : price ρ T ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := zero_lt_one.trans_le ht
  rw [price, Set.mem_Icc]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by
    linarith only [le_mul_of_one_le_right hρ ht])⟩

theorem share_price (hρ : 0 ≤ ρ) (ht : 0 ≤ T) :
    share ρ T + price ρ T * T = 1 := by
  unfold share price
  field_simp

variable (hF : Continuous F) (hf : ∀ x, 0 < F x) (hρ : 0 ≤ ρ)
include hF hf hρ

theorem directProb_le_one : directProb ρ F ≤ 1 := by
  rw [prob_factor hF hf]
  have hp := factor_pos hF hf
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))

theorem prob_difference (ht : 0 ≤ T) :
    directProb ρ F - share ρ T =
      directProb ρ F * price ρ T * (T - 2 * factor F) := by
  have hp := factor_pos hF hf
  rw [prob_factor hF hf, share, price]
  field_simp
  ring

theorem share_bound (ht : 0 ≤ T) :
    |directProb ρ F - share ρ T| ≤ price ρ T * |2 * factor F - T| := by
  have hp : 0 ≤ price ρ T := by unfold price; positivity
  rw [prob_difference hF hf hρ ht, abs_mul, abs_of_nonneg
    (mul_nonneg (directProb_pos hF hf hρ).le hp), abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp
    (directProb_le_one hF hf hρ)) (abs_nonneg _)

/-- The two representations of the latent contribution are equal
after multiplying the probability by the latent conditional loss. -/
theorem balance :
    (1 - directProb ρ F) * latentCost F = ρ / 2 * directProb ρ F * (1 - directCost F) := by
  have hp := factor_pos hF hf
  rw [prob_factor hF hf, ← factor_identity hF hf]
  field_simp
  ring

theorem average_decomposition (ht : 0 ≤ T) :
    rewardCost ρ 2 F - price ρ T =
      (1 - price ρ T) * directProb ρ F * directCost F +
      price ρ T * (1 - directProb ρ F) * (T * latentCost F - 1) := by
  rw [average_eq hF hf, price]
  field_simp
  linarith only [congrArg (fun x => ρ * T * x) (balance hF hf hρ)]

theorem price_bound (ht : 1 ≤ T) :
    |rewardCost ρ 2 F - price ρ T| ≤ directCost F + price ρ T * |T * latentCost F - 1| := by
  have hp := price_mem hρ ht
  have hu := directProb_le_one hF hf hρ
  have hl := (directProb_pos hF hf hρ).le
  have hd := directCost_nonneg (fun x => (hf x).le)
  rw [average_decomposition hF hf hρ (zero_le_one.trans ht)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hm := sub_nonneg.mpr hp.2
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left hd ((mul_le_of_le_one_left hl
      (sub_le_self _ hp.1)).trans hu)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hu))]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.1
      (sub_le_self _ hl)) (abs_nonneg _)

theorem increment_identity (ht : 0 ≤ T) :
    rewardCost ρ 2 F - directCost F - price ρ T =
      price ρ T * ((1 - directProb ρ F) * (T * latentCost F - 1) -
        ((1 + 2 * factor F) * directProb ρ F + T * (1 - directProb ρ F)) * directCost F) := by
  have hx : 1 - directProb ρ F =
      price ρ T * (2 * factor F * directProb ρ F + T * (1 - directProb ρ F)) := by
    have hp := factor_pos hF hf
    rw [prob_factor hF hf, price]
    field_simp
    ring
  have he := average_decomposition hF hf hρ ht
  linarith only [he, congrArg (fun x => x * directCost F) hx]

theorem increment_bound (ht : 0 ≤ T) :
    |rewardCost ρ 2 F - directCost F - price ρ T| ≤
      price ρ T * (|T * latentCost F - 1| + (1 + 2 * factor F + T) * directCost F) := by
  have hK := factor_pos hF hf
  have hp := directProb_pos hF hf hρ
  have hu := directProb_le_one hF hf hρ
  have hd := directCost_nonneg (fun x => (hf x).le)
  have hl := sub_nonneg.mpr hu
  rw [increment_identity hF hf hρ ht, abs_mul, abs_of_nonneg
    (show 0 ≤ price ρ T by unfold price; positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_))
    (by unfold price; positivity)
  · rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hp.le)
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_right (by positivity) hu)
      (mul_le_of_le_one_right ht (sub_le_self _ hp.le))) hd

end Rati.SLT.ProductModel
