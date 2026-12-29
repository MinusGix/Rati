/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogSlope

/-! # Strict decay tests for a logarithmic rate

A negative rate absorbs any fixed power of the scale.
This works for arbitrary diverging normalizations.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology
variable {T X : ℕ → ℝ} {v s : ℝ}

theorem negative_log_rate (ht : Tendsto T atTop atTop) (hp : ∀ᶠ n in atTop, 0 < X n)
    (hx : Tendsto (fun n => log (X n) / T n) atTop (𝓝 v)) (hv : v < 0) :
    Tendsto X atTop (𝓝 0) := by
  have h := tendsto_neg_atTop_atBot.comp (hx.neg.pos_mul_atTop (neg_pos.mpr hv) ht)
  refine (tendsto_exp_atBot.comp h).congr' ?_
  filter_upwards [hp, ht.eventually (eventually_gt_atTop 0)] with n hn h₁
  simp only [Function.comp_apply, neg_mul, neg_neg, div_mul_cancel₀ _ h₁.ne', exp_log hn]

theorem log_rate_shift (ht : Tendsto T atTop atTop) (hp : ∀ᶠ n in atTop, 0 < X n)
    (hx : Tendsto (fun n => log (X n) / T n) atTop (𝓝 v)) (s : ℝ) (k : ℕ) :
    Tendsto (fun n => log (exp (s * T n) * T n ^ k * X n) / T n) atTop (𝓝 (s + v)) := by
  have h := (((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul
    (k : ℝ)).const_add s).add hx
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hp, ht.eventually (eventually_gt_atTop 0)] with n hn h₁
  rw [log_mul (by positivity) hn.ne', log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow,
    add_div, add_div, mul_div_cancel_right₀ _ h₁.ne', mul_div_assoc]
  rfl

theorem subcritical_decay (ht : Tendsto T atTop atTop) (hp : ∀ᶠ n in atTop, 0 < X n)
    (hx : Tendsto (fun n => log (X n) / T n) atTop (𝓝 v)) (hs : s + v < 0) (k : ℕ) :
    Tendsto (fun n => exp (s * T n) * T n ^ k * X n) atTop (𝓝 0) := by
  refine negative_log_rate ht ?_ (log_rate_shift ht hp hx s k) hs
  filter_upwards [hp, ht.eventually (eventually_gt_atTop 0)] with n hn h₁ using by positivity

end Rati.SLT.Switch
