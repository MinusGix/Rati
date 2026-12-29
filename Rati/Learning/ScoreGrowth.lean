/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IteratedLog

/-! # Strong laws from an iterated-logarithm upper bound

All statements concern individual paths. The clock need not be
deterministic or strictly increasing. A fixed additive offset in
the clock has no effect on the first-order law.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {S T : ℕ → ℝ}

namespace LILUpper
variable (h : LILUpper S T) (ht : Tendsto T atTop atTop)
include h ht

theorem sublog :
    Tendsto (fun n => S n ^ 2 / T n / Real.log (T n)) atTop (𝓝 0) := by
  have he := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp ht)).const_mul 3
  simp only [Function.comp_apply, id_eq, mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [h 3 (by norm_num), ht.eventually (eventually_gt_atTop 1)] with n hn hp
  have ht' := zero_lt_one.trans hp
  rw [Real.norm_of_nonneg (by have := Real.log_pos hp; positivity), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos hp).le
  rw [div_le_iff₀ ht', mul_right_comm]
  exact hn

theorem sublinear : Tendsto (fun n => S n / T n) atTop (𝓝 0) := by
  have hh := (h.sublog ht).mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht)
  rw [mul_zero] at hh
  have he : Tendsto (fun n => (S n / T n) ^ 2) atTop (𝓝 0) := by
    refine hh.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
    change S n ^ 2 / T n / Real.log (T n) * (Real.log (T n) / T n) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ (Real.log_pos hn).ne', div_pow, div_div,
      sq (T n)]
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using he.sqrt

theorem sublinear_shift (c : ℝ) : Tendsto (fun n => S n / (T n - c)) atTop (𝓝 0) := by
  have he := (h.sublinear ht).div ((ht.const_div_atTop c).const_sub 1) (by norm_num)
  rw [zero_div] at he
  refine he.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  rw [Pi.div_apply, ← div_self hn.ne', div_sub_div_same, div_div_div_cancel_right₀ hn.ne']

end LILUpper
end Rati.Learning
