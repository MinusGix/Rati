/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogOffset

/-! # Converting a displacement to log odds

A bounded displacement in the square root of twice the
divergence survives in its exponential. The subtraction
of one in the inverse stake map has no effect.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {B X Y Z : ℕ → ℝ} {r s v u a b k : ℝ}

theorem quadratic_offset (hb : Tendsto B atTop atTop)
    (hx : Tendsto (fun n => X n - √(log (B n))) atTop (𝓝 v))
    (hy : Tendsto (fun n => Y n - X n ^ 2 / 2) atTop (𝓝 0)) :
    LogOffset B (fun n => exp (Y n)) v := by
  have ht := window_root_log.comp hb
  have he := hx.mul ((hx.div_atTop ht).div_const 2 |>.add_const 1)
  have hh := (hy.div_atTop ht).add he
  simp only [zero_div, zero_add, mul_one] at hh
  refine ⟨.of_forall fun _ => exp_pos _, hh.congr' ?_⟩
  filter_upwards [hb.eventually (eventually_gt_atTop 1)] with n hn
  have hp := log_pos hn
  simp only [Function.comp_apply, log_exp]
  field_simp
  nlinarith only [sq_sqrt hp.le]

theorem LogOffset.grows (h : LogOffset B X v) (hb : Tendsto B atTop atTop) :
    Tendsto X atTop atTop := by
  have ht := window_root_log.comp hb
  have hh := h.limit.add_atTop (ht.atTop_div_const zero_lt_two)
  refine (tendsto_exp_atTop.comp (hh.atTop_mul_atTop₀ ht)).congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 1), h.positive] with n hn hx
  have hp := log_pos hn
  simp only [Function.comp_apply]
  rw [add_mul, div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne', div_mul_eq_mul_div,
    mul_self_sqrt hp.le, sub_add_cancel, exp_log hx]

theorem LogOffset.sub_one (h : LogOffset B X v) (hb : Tendsto B atTop atTop) :
    LogOffset B (fun n => X n - 1) v := by
  have ht := h.grows hb
  have hh := (ht.inv_tendsto_atTop.const_sub 1)
  rw [sub_zero] at hh
  have he := h.limit.add ((hh.log one_ne_zero).div_atTop (window_root_log.comp hb))
  rw [add_zero] at he
  have hp := ht.eventually (eventually_gt_atTop 1)
  refine ⟨hp.mono fun _ hn => sub_pos.mpr hn, he.congr' ?_⟩
  filter_upwards [hp] with n hn
  have hx := zero_lt_one.trans hn
  have hl : 0 < 1 - (X n)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hn)
  simp only [Function.comp_apply, Pi.inv_apply, ← add_div]
  rw [sub_add_eq_add_sub, ← log_mul hx.ne' hl.ne', mul_sub, mul_one, mul_inv_cancel₀ hx.ne']

end Rati.SLT.Switch
