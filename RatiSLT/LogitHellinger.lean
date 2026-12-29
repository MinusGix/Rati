/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DiscountProbe
import RatiSLT.HellingerBet

/-! # Hellinger distance between logistic predictions

The normalized geometric mean of two predictions is the prediction
at the midpoint of their half log odds. The negative log affinity is
the mean KL cost of predicting either endpoint from this midpoint.
The upper quadratic bound is global and the lower one is uniform on
every bounded interval.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning Hellinger Real Set

variable {u v B : ℝ}

def midpointLoss (u v : ℝ) :=
  (klDiv (choice ((u + v) / 2)) (choice u) +
    klDiv (choice ((u + v) / 2)) (choice v)) / 2

theorem midpointLoss_nonneg (u v : ℝ) : 0 ≤ midpointLoss u v :=
  div_nonneg (add_nonneg (klDiv_nonneg fun _ _ => (choice_pos _ _).ne')
    (klDiv_nonneg fun _ _ => (choice_pos _ _).ne')) zero_le_two

theorem midpoint_geometric (u v : ℝ) (b : Bool) :
    √(choice u b * choice v b) =
      choice ((u + v) / 2) b * exp (-midpointLoss u v) := by
  have hl (x : ℝ) := log_ratio_sub ((u + v) / 2) x b
  simp only [log_div (choice_pos _ _).ne' (choice_pos _ _).ne'] at hl
  apply log_injOn_pos
  · exact sqrt_pos.mpr (mul_pos (choice_pos _ _) (choice_pos _ _))
  · exact mul_pos (choice_pos _ _) (exp_pos _)
  rw [log_sqrt (mul_pos (choice_pos u b) (choice_pos v b)).le,
    log_mul (choice_pos _ _).ne' (choice_pos _ _).ne',
    log_mul (choice_pos _ _).ne' (exp_pos _).ne', log_exp]
  simp only [midpointLoss, kl_choice_eq]
  linarith only [hl u, hl v]

theorem affinity_choice (u v : ℝ) :
    bhattacharyya (choice u) (choice v) = exp (-midpointLoss u v) := by
  simp only [bhattacharyya, midpoint_geometric, ← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]

theorem gap_choice (u v : ℝ) :
    gap (choice u) (choice v) = 1 - exp (-midpointLoss u v) := by
  rw [gap, affinity_choice]

theorem midpointLoss_upper (u v : ℝ) : midpointLoss u v ≤ (v - u) ^ 2 / 8 := by
  have hu (x y : ℝ) : klDiv (choice x) (choice y) ≤ (y - x) ^ 2 / 2 := by
    obtain ⟨z, _, he⟩ := kl_choice_taylor x y
    rw [he]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_cosh z)))) zero_le_two
  unfold midpointLoss
  linarith only [hu ((u + v) / 2) u, hu ((u + v) / 2) v]

theorem midpointLoss_lower (hu : |u| ≤ B) (hv : |v| ≤ B) :
    (cosh B ^ 2)⁻¹ * (v - u) ^ 2 / 8 ≤ midpointLoss u v := by
  have hm : |(u + v) / 2| ≤ B := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le u v]
  have hl (x : ℝ) (hx : |x| ≤ B) :
      (cosh B ^ 2)⁻¹ * (x - (u + v) / 2) ^ 2 / 2 ≤
        klDiv (choice ((u + v) / 2)) (choice x) := by
    obtain ⟨z, hz, he⟩ := kl_choice_taylor ((u + v) / 2) x
    have ha : |z| ≤ B := abs_le.mpr (uIcc_subset_Icc (abs_le.mp hm) (abs_le.mp hx) hz)
    have hc : cosh z ≤ cosh B := cosh_le_cosh.mpr (ha.trans (le_abs_self _))
    rw [he]
    gcongr
  unfold midpointLoss
  linarith only [hl u hu, hl v hv]

theorem hellinger_upper (u v : ℝ) :
    gap (choice u) (choice v) ≤ (v - u) ^ 2 / 8 := by
  rw [gap_choice]
  linarith only [add_one_le_exp (-midpointLoss u v), midpointLoss_upper u v]

theorem hellinger_lower (hu : |u| ≤ B) (hv : |v| ≤ B) :
    (v - u) ^ 2 ≤ (8 * cosh B ^ 2 * (1 + B ^ 2 / 2)) * gap (choice u) (choice v) := by
  have hm := midpointLoss_lower hu hv
  rw [inv_mul_eq_div, div_right_comm, div_le_iff₀ (sq_pos_of_pos (cosh_pos _))] at hm
  have hd : midpointLoss u v ≤ B ^ 2 / 2 := by
    refine (midpointLoss_upper u v).trans ?_
    have hs := (abs_sub _ _).trans (add_le_add hv hu)
    nlinarith [sq_abs (v - u), pow_le_pow_left₀ (abs_nonneg _) hs 2]
  have he := add_one_le_exp (midpointLoss u v)
  have ht : midpointLoss u v ≤ (1 + midpointLoss u v) * gap (choice u) (choice v) := by
    rw [gap_choice, exp_neg, mul_one_sub, ← div_eq_mul_inv]
    rw [add_comm (midpointLoss u v) 1] at he
    linarith [(div_le_one (exp_pos _)).mpr he]
  have hw := ht.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd) (gap_nonneg _ _))
  linarith only [hm, mul_le_mul_of_nonneg_left hw (sq_nonneg (cosh B))]

end Rati.SLT.DiscountProbe
