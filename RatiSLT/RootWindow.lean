/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogRootLimit
import RatiSLT.TransitionWidth

/-! # Square-root log exposure is within the cubic range

A positive multiple of this scale contributes only a
negligible logarithmic correction to the prior odds.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {x y t r U G B J : ℕ → ℝ} {a b u v K L k d : ℝ}

theorem log_multiple (ht : Tendsto t atTop atTop) (ha : 0 < a) :
    Tendsto (fun n => log (a * t n) / t n) atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := log a)).div_atTop ht
  have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h := h₁.add h₂
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  rw [log_mul ha.ne' hn.ne', add_div]
  rfl

theorem log_factor (ht : Tendsto t atTop atTop) (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ᶠ n in atTop, x n ∈ Icc (a * t n) (b * t n)) :
    Tendsto (fun n => log (x n) / t n) atTop (𝓝 0) := by
  have he := ht.eventually (eventually_gt_atTop 0)
  refine (log_multiple ht ha).squeeze' (log_multiple ht hb) ?_ ?_
  · filter_upwards [hx, he] with n hn ht'
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) hn.1) ht'.le
  filter_upwards [hx, he] with n hn ht'
  exact div_le_div_of_nonneg_right (log_le_log ((mul_pos ha ht').trans_le hn.1) hn.2) ht'.le

theorem log_cubic :
    Tendsto (fun x : ℝ => √(log x) ^ 3 / √x) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop 3 zero_lt_one).tendsto_div_nhds_zero.sqrt
  simp only [sqrt_zero, rpow_ofNat, rpow_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have := log_pos hx
  rw [sqrt_div (by positivity)]
  have he : (√(log x) ^ 3) ^ 2 = log x ^ 3 := by
    rw [← pow_mul, mul_comm 3 2, pow_mul, sq_sqrt this.le]
  rw [← he, sqrt_sq (by positivity)]

theorem log_cubic_range (hb : Tendsto B atTop atTop)
    (hj : ∀ n, B n ≤ J n) :
    CubicRange (fun n => √(J n)) (fun n => √(log (B n))) := by
  refine ⟨tendsto_sqrt_atTop.comp (tendsto_atTop_mono hj hb), window_root_log.comp hb,
    squeeze_zero' (.of_forall fun _ => by positivity) ?_ (log_cubic.comp hb)⟩
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
  exact div_le_div_of_nonneg_left (by positivity)
    (by positivity) (sqrt_le_sqrt (hj n))

end Rati.SLT.Switch
