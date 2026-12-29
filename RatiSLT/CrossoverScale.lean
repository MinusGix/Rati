/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GapStability

/-! # The scale of the transition at a moving decision threshold

The center in price units is proportional to square-root
exposure divided by the square root of log exposure. A
relative shift of one over square-root log exposure can
already change the normalized margin by a constant.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {x y a b c B U D E M k K L A w p r s J T : ℝ}

def windowScale (B : ℝ) := √B / √(log B)

def windowRate (B : ℝ) := windowScale B / B

def windowPenalty (z : ℝ) := 1 + max z 0 ^ 2

theorem windowRate_eq (B : ℝ) :
    windowRate B = 1 / (√B * √(log B)) := by
  rw [windowRate, windowScale, div_right_comm, sqrt_div_self', div_div]

theorem windowScale_pos (h : 1 < B) : 0 < windowScale B :=
  div_pos (sqrt_pos.mpr (zero_lt_one.trans h)) (sqrt_pos.mpr (log_pos h))

theorem windowRate_pos (h : 1 < B) : 0 < windowRate B :=
  div_pos (windowScale_pos h) (zero_lt_one.trans h)

theorem windowPenalty_pos (z : ℝ) : 0 < windowPenalty z := by
  unfold windowPenalty
  positivity

theorem windowScale_grows : Tendsto windowScale atTop atTop := by
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hh := ht.sqrt
  rw [sqrt_zero] at hh
  have he : Tendsto (fun x : ℝ => √(log x / x)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, (eventually_gt_atTop 1).mono fun x hx =>
      sqrt_pos.mpr (div_pos (log_pos hx) (zero_lt_one.trans hx))⟩
  refine (tendsto_inv_nhdsGT_zero.comp he).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [Function.comp_apply, sqrt_div (log_pos hx).le, inv_div, windowScale]

theorem windowScale_mul (h : 1 < B) : windowScale B * √(log B) = √B :=
  div_mul_cancel₀ _ (sqrt_pos.mpr (log_pos h)).ne'

theorem windowRate_mul (h : 1 < B) : windowRate B * log B = √(log B) / √B := by
  have hb := zero_lt_one.trans h
  have hl := log_pos h
  rw [windowRate_eq B, one_div, inv_mul_eq_div]
  field_simp
  rw [sq_sqrt hl.le]

theorem window_root_log : Tendsto (fun B : ℝ => √(log B)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_log_atTop

theorem windowPenalty_bounds (h : |x - y| ≤ a) :
    windowPenalty x ≤ (2 + 2 * a ^ 2) * windowPenalty y ∧
      windowPenalty y ≤ (2 + 2 * a ^ 2) * windowPenalty x := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  have hx := positive_sq_bound hh
  rw [← neg_sub, neg_sq] at hh
  have hy := positive_sq_bound hh
  unfold windowPenalty
  constructor
  · linarith only [hx, mul_nonneg (sq_nonneg a) (sq_nonneg (max y 0))]
  linarith only [hy, mul_nonneg (sq_nonneg a) (sq_nonneg (max x 0))]

end Rati.SLT.Switch
