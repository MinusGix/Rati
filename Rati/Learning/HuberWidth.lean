/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A growing absolute width and a shrinking standardized width -/

noncomputable section
namespace Rati.Learning.Huber
open Set Filter Real
open scoped Topology

variable {x y z h r d v u c : ℝ}
variable {s t a b : ℝ} {k m n : ℕ}

def scale (t : ℝ) := 10 + log (log t)

def width (t : ℝ) := √t / scale t

theorem half_log (ht : 2 ≤ t) : 1 / 2 ≤ log t :=
  le_trans (by linarith only [Real.log_two_gt_d9]) (log_le_log zero_lt_two ht)

theorem scale_ge (ht : 2 ≤ t) : 9 ≤ scale t := by
  have hh := log_le_log (by norm_num) (half_log ht)
  rw [one_div, log_inv] at hh
  unfold scale
  linarith only [hh, Real.log_two_lt_d9]

theorem scale_pos (ht : 2 ≤ t) : 0 < scale t := (by norm_num : (0 : ℝ) < 9).trans_le (scale_ge ht)

theorem width_pos (ht : 2 ≤ t) : 0 < width t :=
  div_pos (Real.sqrt_pos.mpr (zero_lt_two.trans_le ht)) (scale_pos ht)

theorem scale_mono (ht : 2 ≤ t) (hs : t ≤ s) : scale t ≤ scale s :=
  add_le_add le_rfl (log_le_log (log_pos (one_lt_two.trans_le ht))
    (log_le_log (zero_lt_two.trans_le ht) hs))

theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_log_atTop.comp tendsto_log_atTop)

private theorem width_deriv (ht : 2 ≤ t) :
    HasDerivAt width ((1 / (2 * √t) * scale t - √t * (1 / t / log t)) / scale t ^ 2) t := by
  have hp := zero_lt_two.trans_le ht
  have hl := log_pos (one_lt_two.trans_le ht)
  have hd := (((hasDerivAt_id' t).log hp.ne').log hl.ne').const_add 10
  exact (Real.hasDerivAt_sqrt hp.ne').div hd (scale_pos ht).ne'

theorem width_mono : MonotoneOn width (Ici 2) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx =>
    (width_deriv hx).continuousAt.continuousWithinAt)
    (fun x hx => (width_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => ?_
  have ht : 2 ≤ x := interior_subset hx
  have hp := zero_lt_two.trans_le ht
  have hl := log_pos (one_lt_two.trans_le ht)
  rw [(width_deriv ht).deriv]
  apply div_nonneg _ (sq_nonneg _)
  apply sub_nonneg.mpr
  have hb : 2 ≤ scale x * log x := by
    linarith only [mul_le_mul (scale_ge ht) (half_log ht) (by norm_num) (scale_pos ht).le]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hb hp.le, sq_sqrt hp.le]

theorem width_top : Tendsto width atTop atTop := by
  have hh := (isLittleO_log_rpow_atTop (by norm_num :
    (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  simp only [← Real.sqrt_eq_rpow] at hh
  have hu := ((tendsto_const_nhds (x := (10 : ℝ))).div_atTop tendsto_sqrt_atTop).add hh
  rw [add_zero] at hu
  apply tendsto_atTop_mono' atTop (f₁ := fun t => √t / (10 + log t))
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    exact div_le_div_of_nonneg_left (sqrt_nonneg _) (scale_pos ht)
      (add_le_add le_rfl (log_le_self (log_pos (one_lt_two.trans_le ht)).le))
  refine tendsto_atTop.mpr fun b => ?_
  have hv := hu.const_mul b
  rw [mul_zero] at hv
  filter_upwards [eventually_ge_atTop (2 : ℝ), hv.eventually (gt_mem_nhds zero_lt_one)]
    with t ht hh
  have hp := zero_lt_two.trans_le ht
  have hl := log_pos (one_lt_two.trans_le ht)
  rw [← add_div, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hh
  exact (le_div_iff₀ (by positivity)).mpr hh.le

end Rati.Learning.Huber
