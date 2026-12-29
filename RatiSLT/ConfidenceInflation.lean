/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceRadius

/-! # The power of the logarithmic correction

At inverse resolution T / sqrt(c U), the priced volume is
asymptotic to c^(l/2) times its original scale multiplied by
U^(l/2). This ratio concerns the scales, so only two-sided
bounds on the actual volume will be needed.
-/

noncomputable section
namespace Rati.SLT.ConfidenceRadius
open MeasureTheory Set Filter SingularLearningTheory Asymptotics Real
open scoped Topology

variable {l m c : ℝ} {T U C : ℕ → ℝ}

theorem resolution_power {n : ℕ} (ht : 0 < T n) (hu : 0 < U n) (hc : 0 < c) (l : ℝ) :
    resolution T U c n ^ (-l) = T n ^ (-l) * (c ^ (l / 2) * U n ^ (l / 2)) := by
  rw [resolution, div_rpow ht.le (sqrt_nonneg _), rpow_neg (sqrt_nonneg _), div_inv_eq_mul,
    sqrt_eq_rpow, ← rpow_mul (by positivity), show (1 / 2 : ℝ) * l = l / 2 by ring,
    mul_rpow hc.le hu.le]

theorem scaled_volume (ht : Tendsto T atTop atTop) (hu : Tendsto U atTop atTop)
    (h : Tendsto (fun n => log (U n) / log (T n)) atTop (𝓝 0))
    (hc : 0 < c) (l m : ℝ) :
    Tendsto (fun n => laplaceScale l m (resolution T U c n) /
      (laplaceScale l m (T n) * U n ^ (l / 2))) atTop (𝓝 (c ^ (l / 2))) := by
  have hh := ((log_resolution ht hu h hc).rpow_const (p := m - 1)
    (Or.inl one_ne_zero)).const_mul (c ^ (l / 2))
  rw [one_rpow, mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    hu.eventually (eventually_gt_atTop 0),
    (resolution_grows ht hu h hc).eventually (eventually_gt_atTop 1)] with n hn he hr
  have hp := zero_lt_one.trans hn
  have h₀ := log_pos hn
  rw [div_rpow (log_pos hr).le h₀.le, laplaceScale, laplaceScale,
    resolution_power hp he hc]
  field_simp

variable (ht : Tendsto T atTop atTop) (hc : Tendsto C atTop atTop)
    (hs : Tendsto (priced C T l m) atTop (𝓝 0)) (hl : 0 < l)
include ht hc hs

theorem rate_pos : ∀ᶠ n in atTop, 0 < rate C T l m n := by
  filter_upwards [ht.eventually laplaceScale_eventually_pos,
    hc.eventually (eventually_gt_atTop 0),
    (budget_grows ht hc hs).eventually (eventually_gt_atTop 0)] with n h₁ h₂ h₃
  exact mul_pos (mul_pos h₂ h₁) (rpow_pos_of_pos h₃ _)

omit hs in
theorem exp_budget : ∀ᶠ n in atTop, exp (-budget C T l m n) = priced C T l m n := by
  filter_upwards [ht.eventually laplaceScale_eventually_pos,
    hc.eventually (eventually_gt_atTop 0)] with n h₁ h₂
  rw [budget, neg_neg]
  exact exp_log (mul_pos h₂ h₁)

include hl in
theorem priced_volume (ha : 0 < c) :
    Tendsto (fun n => C n * laplaceScale l m (resolution T (budget C T l m) c n) /
      rate C T l m n) atTop (𝓝 (c ^ (l / 2))) := by
  refine (scaled_volume ht (budget_grows ht hc hs) (log_budget ht hc hs hl) ha l m).congr' ?_
  filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
  rw [rate, priced, mul_assoc (C n) (laplaceScale l m (T n)), mul_div_mul_left _ _ hn.ne']

theorem rate_over_miss (ha : c < 1) :
    Tendsto (fun n => rate C T l m n / exp (-(c * budget C T l m n)))
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (l / 2) _
    (sub_pos.mpr ha)).comp (budget_grows ht hc hs)
  refine h.congr' ?_
  filter_upwards [exp_budget (l := l) (m := m) ht hc] with n hn
  simp only [Function.comp_apply, rate]
  rw [← hn, mul_comm (exp _), mul_div_assoc, ← exp_sub]
  congr 2
  ring

end Rati.SLT.ConfidenceRadius
