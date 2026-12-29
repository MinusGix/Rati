/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CubicRange

/-! # Resolving a log stake to a vanishing error in Fisher units

The leading term is half a square. A linear correction to
the logarithm becomes an additive correction to its root.
The added one inside the logarithm is allowed.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {x y t r U G B J : ℕ → ℝ} {a b u v K L k d : ℝ}

theorem sqrt_linear (ht : Tendsto t atTop atTop)
    (hu : Tendsto (fun n => (U n - t n ^ 2 / 2) / t n) atTop (𝓝 a)) :
    Tendsto (fun n => √(2 * U n) - t n) atTop (𝓝 a) := by
  have hh := (hu.div_atTop ht).const_mul 2
  have he : Tendsto (fun n => 2 * U n / t n ^ 2) atTop (𝓝 1) := by
    have hl := hh.add_const 1
    rw [mul_zero, zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    field_simp
    ring
  have h₁ := he.sqrt.add_const 1
  rw [sqrt_one] at h₁
  have hr := (hu.const_mul 2).div h₁ (by norm_num)
  rw [show 2 * a / (1 + 1) = a by ring] at hr
  refine hr.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0), he.eventually_const_lt zero_lt_one]
    with n hn hx
  have hp := (div_pos_iff_of_pos_right (by positivity : 0 < t n ^ 2)).mp hx
  rw [Pi.div_apply, sqrt_div hp.le, sqrt_sq hn.le]
  field_simp
  nlinarith only [sq_sqrt hp.le]

theorem log_one_correction (hx : 1 ≤ a) :
    log (1 + a) - log a ∈ Icc (0 : ℝ) (log 2) := by
  have hp := zero_lt_one.trans_le hx
  refine ⟨sub_nonneg.mpr (log_le_log hp (by linarith)), ?_⟩
  rw [sub_le_iff_le_add, ← log_mul (by norm_num) hp.ne']
  exact log_le_log (by positivity) (by linarith)

theorem log_root_limit (ht : Tendsto t atTop atTop) (hx : ∀ᶠ n in atTop, 0 < x n)
    (hl : Tendsto (fun n => (log (x n) - t n ^ 2 / 2) / t n) atTop (𝓝 a)) :
    Tendsto (fun n => √(2 * log (1 + x n)) - t n) atTop (𝓝 a) := by
  have he : Tendsto (fun n => log (x n) / t n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right _ (a - 1) (ht.atTop_div_const zero_lt_two))
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hl.eventually_const_lt (sub_lt_self _ zero_lt_one)] with n hn h
    rw [lt_div_iff₀ hn] at h
    rw [le_div_iff₀ hn]
    linarith
  have hz := (tendsto_const_nhds (x := log 2)).div_atTop ht
  have hu := hl.add hz
  rw [add_zero] at hu
  have hp : ∀ᶠ n in atTop, log (1 + x n) - log (x n) ∈ Icc (0 : ℝ) (log 2) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0), he.eventually (eventually_ge_atTop 0),
      hx] with n hn h hp
    rw [le_div_iff₀ hn, zero_mul] at h
    exact log_one_correction ((log_nonneg_iff hp).mp h)
  refine sqrt_linear ht (hl.squeeze' hu ?_ ?_)
  · filter_upwards [ht.eventually (eventually_ge_atTop 0), hp] with n hn h
    exact div_le_div_of_nonneg_right (by linarith [h.1]) hn
  filter_upwards [ht.eventually (eventually_ge_atTop 0), hp] with n hn h
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [h.2]) hn

end Rati.SLT.Switch
