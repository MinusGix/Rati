/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RegretExponent

/-! # Weights near square root exposure

Logarithmic corrections are measured on the scale of
square root log exposure. A strict difference in offsets
dominates every constant factor.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {B X Y Z : ℕ → ℝ} {r s v u a b k : ℝ}

def offsetWeight (B : ℕ → ℝ) (v : ℝ) (n : ℕ) :=
  exp (log (B n) / 2 + v * √(log (B n)))

structure LogOffset (B X : ℕ → ℝ) (v : ℝ) : Prop where
  positive : ∀ᶠ n in atTop, 0 < X n
  limit : Tendsto (fun n => (log (X n) - log (B n) / 2) / √(log (B n))) atTop (𝓝 v)

theorem LogOffset.standard (hb : Tendsto B atTop atTop) (v : ℝ) :
    LogOffset B (offsetWeight B v) v := by
  refine ⟨.of_forall fun _ => exp_pos _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hb.eventually (eventually_gt_atTop 1)] with n hn
  rw [offsetWeight, log_exp, add_sub_cancel_left, mul_div_cancel_right₀ _
    (sqrt_pos.mpr (log_pos hn)).ne']

theorem LogOffset.shift (h : LogOffset B X v) (hb : Tendsto B atTop atTop) (a : ℝ) :
    LogOffset B (fun n => exp (a * √(log (B n))) * X n) (a + v) := by
  refine ⟨h.positive.mono fun _ hn => mul_pos (exp_pos _) hn, ?_⟩
  refine (h.limit.const_add a).congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 1), h.positive] with n hn hx
  rw [log_mul (exp_pos _).ne' hx.ne', log_exp, add_sub_assoc, add_div,
    mul_div_cancel_right₀ _ (sqrt_pos.mpr (log_pos hn)).ne']

theorem LogOffset.log_ratio (h : LogOffset B X v) (h' : LogOffset B Y u) :
    Tendsto (fun n => log (X n / Y n) / √(log (B n))) atTop (𝓝 (v - u)) := by
  refine (h.limit.sub h'.limit).congr' ?_
  filter_upwards [h.positive, h'.positive] with n hx hy
  rw [log_div hx.ne' hy.ne', ← sub_div, sub_sub_sub_cancel_right]

theorem LogOffset.dominates (h : LogOffset B X v) (h' : LogOffset B Y u)
    (hb : Tendsto B atTop atTop) (hu : u < v) :
    Tendsto (fun n => X n / Y n) atTop atTop := by
  have hh := (h.log_ratio h').pos_mul_atTop (sub_pos.mpr hu) (window_root_log.comp hb)
  refine (tendsto_exp_atTop.comp hh).congr' ?_
  filter_upwards [h.positive, h'.positive, hb.eventually (eventually_gt_atTop 1)]
    with n hx hy hn
  simp only [Function.comp_apply]
  rw [div_mul_cancel₀ _ (sqrt_pos.mpr (log_pos hn)).ne', exp_log (div_pos hx hy)]

theorem LogOffset.smaller (h : LogOffset B X v) (h' : LogOffset B Y u)
    (hb : Tendsto B atTop atTop) (hu : v < u) :
    Tendsto (fun n => X n / Y n) atTop (𝓝 0) := by
  exact (h'.dominates h hb hu).inv_tendsto_atTop.congr fun _ => inv_div _ _

end Rati.SLT.Switch
