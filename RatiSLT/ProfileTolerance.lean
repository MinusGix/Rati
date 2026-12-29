/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RiskProfileLimit

/-! # Replacing an approximate margin uniformly

The new margin may be unbounded. Its absolute difference
from the old one must go to zero.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {x y t r U G B J : ℕ → ℝ} {a b u v K L k d : ℝ}

theorem max_close (h : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    Tendsto (fun n => max (x n) 0 - max (y n) 0) atTop (𝓝 0) := by
  have ht := h.abs
  rw [abs_zero] at ht
  refine squeeze_zero_norm' (.of_forall fun n => ?_) ht
  rw [Real.norm_eq_abs]
  exact abs_max_sub_max_le_abs _ _ _

theorem penalty_difference (a b : ℝ) :
    |(1 + a ^ 2) / (1 + b ^ 2) - 1| ≤ |a - b| ^ 2 + |a - b| := by
  have he : (1 + a ^ 2) / (1 + b ^ 2) - 1 =
      ((a - b) ^ 2 + 2 * b * (a - b)) / (1 + b ^ 2) := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos (by positivity : 0 < 1 + b ^ 2), div_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), add_mul, abs_pow]
  refine add_le_add (le_mul_of_one_le_right (by positivity) (by nlinarith)) ?_
  rw [mul_comm |a - b|]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (|b| - 1), sq_abs b])
    (abs_nonneg _)

theorem penalty_limit (h : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    Tendsto (fun n => (1 + x n ^ 2) / (1 + y n ^ 2)) atTop (𝓝 1) := by
  have ht := (h.abs.pow 2).add h.abs
  rw [abs_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun n => ?_) ht)
  rw [Real.norm_eq_abs]
  exact penalty_difference _ _

theorem profile_rescale (h : Tendsto (fun n => x n - y n) atTop (𝓝 0))
    (hr : Tendsto (fun n => r n / (1 + x n ^ 2)) atTop (𝓝 1)) :
    Tendsto (fun n => r n / (1 + y n ^ 2)) atTop (𝓝 1) := by
  have ht := hr.mul (penalty_limit h)
  rw [one_mul] at ht
  refine ht.congr fun n => ?_
  field_simp

end Rati.SLT.Switch
