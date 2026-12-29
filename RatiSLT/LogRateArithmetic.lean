/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogRateDecay

/-! # Rates of positive sums and logarithmic corrections

On a diverging log scale, sums take the larger of the
two rates. A finite second order term on the square root
log scale retains the first order half-power exponent.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology
variable {B T X Y : ℕ → ℝ} {v u s : ℝ}

theorem log_rate_max (ht : Tendsto T atTop atTop) (hp : ∀ᶠ n in atTop, 0 < X n)
    (hq : ∀ᶠ n in atTop, 0 < Y n) (hx : Tendsto (fun n => log (X n) / T n) atTop (𝓝 v))
    (hy : Tendsto (fun n => log (Y n) / T n) atTop (𝓝 u)) :
    Tendsto (fun n => log (max (X n) (Y n)) / T n) atTop (𝓝 (max v u)) := by
  refine (hx.max hy).congr' ?_
  filter_upwards [hp, hq, ht.eventually (eventually_ge_atTop 0)] with n hn hq' h₁
  rw [max_div_div_right h₁]
  rcases le_total (X n) (Y n) with h|h
  · rw [max_eq_right h, max_eq_right (log_le_log hn h)]
  rw [max_eq_left h, max_eq_left (log_le_log hq' h)]

theorem log_rate_add (ht : Tendsto T atTop atTop) (hp : ∀ᶠ n in atTop, 0 < X n)
    (hq : ∀ᶠ n in atTop, 0 < Y n) (hx : Tendsto (fun n => log (X n) / T n) atTop (𝓝 v))
    (hy : Tendsto (fun n => log (Y n) / T n) atTop (𝓝 u)) :
    Tendsto (fun n => log (X n + Y n) / T n) atTop (𝓝 (max v u)) := by
  have hl := log_rate_max ht hp hq hx hy
  have hh := hl.add ((tendsto_const_nhds (x := log 2)).div_atTop ht)
  rw [add_zero] at hh
  have he := ht.eventually (eventually_ge_atTop 0)
  refine hl.squeeze' hh ?_ ?_
  · filter_upwards [hp, hq, he] with n hn hq' h₁
    exact div_le_div_of_nonneg_right (log_le_log (lt_max_of_lt_left hn)
      (max_le (le_add_of_nonneg_right hq'.le) (le_add_of_nonneg_left hn.le))) h₁
  filter_upwards [hp, hq, he] with n hn hq' h₁
  rw [← add_div, ← log_mul (lt_max_of_lt_left hn).ne' (by norm_num), mul_two]
  exact div_le_div_of_nonneg_right (log_le_log (add_pos hn hq')
    (add_le_add (le_max_left _ _) (le_max_right _ _))) h₁

theorem half_power_rate (hb : Tendsto B atTop atTop)
    (hx : Tendsto (fun n => (log (X n) + log (B n) / 2) / √(log (B n))) atTop (𝓝 v)) :
    Tendsto (fun n => log (X n) / log (B n)) atTop (𝓝 (-(1 / 2))) := by
  have ht := (hx.div_atTop (window_root_log.comp hb)).sub_const (1 / 2)
  rw [zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 1)] with n hn
  have hl := log_pos hn
  rw [Function.comp_apply, div_div, mul_self_sqrt hl.le]
  field_simp
  ring

theorem half_power_decay (hb : Tendsto B atTop atTop) (hp : ∀ᶠ n in atTop, 0 < X n)
    (hx : Tendsto (fun n => (log (X n) + log (B n) / 2) / √(log (B n))) atTop (𝓝 v)) :
    PowerDecay B X (1 / 2) := by
  intro s hs
  have he := subcritical_decay (tendsto_log_atTop.comp hb) hp (half_power_rate hb hx)
    (s := s) (by linarith) 0
  refine he.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
  rw [pow_zero, mul_one, rpow_def_of_pos hn, mul_comm s]
  rfl

end Rati.SLT.Switch
