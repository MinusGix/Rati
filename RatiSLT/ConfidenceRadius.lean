/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeScale

/-! # Rescaling a power-log volume by a confidence radius

Write U for the negative log of the priced volume. In the
learnable regime U diverges, while log U stays negligible
relative to log T. Thus the logarithmic part of the volume
has asymptotic ratio one at the larger radius.
-/

noncomputable section
namespace Rati.SLT.ConfidenceRadius
open MeasureTheory Set Filter SingularLearningTheory Asymptotics Real
open scoped Topology

variable {l m c : ℝ} {T U C : ℕ → ℝ}

def priced (C T : ℕ → ℝ) (l m : ℝ) (n : ℕ) := C n * laplaceScale l m (T n)

def budget (C T : ℕ → ℝ) (l m : ℝ) (n : ℕ) := -log (priced C T l m n)

def resolution (T U : ℕ → ℝ) (c : ℝ) (n : ℕ) := T n / √(c * U n)

def rate (C T : ℕ → ℝ) (l m : ℝ) (n : ℕ) :=
  priced C T l m n * budget C T l m n ^ (l / 2)

theorem budget_grows (ht : Tendsto T atTop atTop) (hc : Tendsto C atTop atTop)
    (hs : Tendsto (priced C T l m) atTop (𝓝 0)) :
    Tendsto (budget C T l m) atTop atTop := by
  have h : Tendsto (priced C T l m) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hs, ?_⟩
    filter_upwards [ht.eventually laplaceScale_eventually_pos,
      hc.eventually (eventually_gt_atTop 0)] with n hn hp
    exact mul_pos hp hn
  exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h)

theorem log_budget (ht : Tendsto T atTop atTop) (hc : Tendsto C atTop atTop)
    (hs : Tendsto (priced C T l m) atTop (𝓝 0)) (hl : 0 < l) :
    Tendsto (fun n => log (budget C T l m n) / log (T n)) atTop (𝓝 0) := by
  have hh := tendsto_log_atTop.comp ht
  have hu := budget_grows ht hc hs
  have hm := ((tendsto_const_nhds (x := log (l + 1))).div_atTop hh).add
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hh)
  rw [add_zero] at hm
  refine squeeze_zero' ?_ ?_ hm
  · filter_upwards [ht.eventually (eventually_ge_atTop 1),
      hu.eventually (eventually_ge_atTop 1)] with n hn he
    exact div_nonneg (log_nonneg he) (log_nonneg hn)
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    hu.eventually (eventually_gt_atTop 0),
    ht.eventually (Spike.small_power_le m (lt_add_one l)),
    hc.eventually (eventually_ge_atTop 1)] with n hn he h h₀
  have hp := zero_lt_one.trans hn
  have h₁ : T n ^ (-(l + 1)) ≤ priced C T l m n :=
    h.trans (le_mul_of_one_le_left (laplaceScale_pos hn).le h₀)
  have h₂ := log_le_log (rpow_pos_of_pos hp _) h₁
  rw [log_rpow hp, neg_mul] at h₂
  have h₃ := log_le_log he (show budget C T l m n ≤ (l + 1) * log (T n) by
    unfold budget
    linarith only [h₂])
  rw [log_mul (by positivity) (log_pos hn).ne'] at h₃
  have h₄ := div_le_div_of_nonneg_right h₃ (log_pos hn).le
  rw [add_div] at h₄
  exact h₄

theorem log_resolution (ht : Tendsto T atTop atTop) (hu : Tendsto U atTop atTop)
    (h : Tendsto (fun n => log (U n) / log (T n)) atTop (𝓝 0)) (hc : 0 < c) :
    Tendsto (fun n => log (resolution T U c n) / log (T n)) atTop (𝓝 1) := by
  have h₀ := (tendsto_const_nhds (x := log c)).div_atTop (tendsto_log_atTop.comp ht)
  have h₁ := ((h₀.add h).div_const 2).const_sub 1
  rw [add_zero, zero_div, sub_zero] at h₁
  refine h₁.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    hu.eventually (eventually_gt_atTop 0)] with n hn hp
  have h₂ := zero_lt_one.trans hn
  have h₃ := log_pos hn
  simp only [resolution, Function.comp_apply]
  rw [log_div h₂.ne' (by positivity), log_sqrt (by positivity), log_mul hc.ne' hp.ne']
  field_simp

theorem resolution_grows (ht : Tendsto T atTop atTop) (hu : Tendsto U atTop atTop)
    (h : Tendsto (fun n => log (U n) / log (T n)) atTop (𝓝 0)) (hc : 0 < c) :
    Tendsto (resolution T U c) atTop atTop := by
  have hh := (tendsto_log_atTop.comp ht).atTop_mul_pos one_pos (log_resolution ht hu h hc)
  refine (tendsto_exp_atTop.comp hh).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    hu.eventually (eventually_gt_atTop 0)] with n hn he
  have hp := zero_lt_one.trans hn
  simp only [Function.comp_apply]
  rw [mul_div_cancel₀ _ (log_pos hn).ne', exp_log (by unfold resolution; positivity)]

end Rati.SLT.ConfidenceRadius
