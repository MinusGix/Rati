/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ObservableBound

/-! # Posterior reports along a moving score

The standardized score need not converge. When its square is
sublogarithmic in information, tests dominated by an observable
have normal approximation error smaller than every inverse power
with exponent less than one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Filter
open scoped Topology
open ProbabilityTheory Observable

variable {D : Design} {a : (n : ℕ) → Fin n → Bool} {g : ℝ → ℝ}
  {f : ℕ → ℝ → ℝ} {q : ℝ}

/-- A deterministic condition on a sequence of records. -/
structure SublogScore (D : Design) (a : (n : ℕ) → Fin n → Bool) : Prop where
  bounded : ∀ n i, |D n i| ≤ 1
  grow : Tendsto (fun n => time (D n)) atTop atTop
  limit : Tendsto (fun n => tilt (D n) (a n) ^ 2 / Real.log (time (D n))) atTop (𝓝 0)

namespace SublogScore

variable (h : SublogScore D a)
include h

theorem strength_top : Tendsto (fun n => strength (D n)) atTop atTop := by
  refine (tendsto_atTop_add_const_left _ (-2) h.grow).congr fun n => ?_
  simp only [time, neg_add_cancel_left]

theorem log_top : Tendsto (fun n => Real.log (time (D n))) atTop atTop :=
  Real.tendsto_log_atTop.comp h.grow

theorem stretch_limit (hq : q < 1) (k : ℕ) (C : ℝ) :
    Tendsto (fun n => time (D n) ^ q *
      (C * stretch (tilt (D n) (a n)) ^ k / time (D n))) atTop (𝓝 0) := by
  have hn := (h.limit.const_mul ((k : ℝ) / curvature)).add_const (q - 1)
  rw [mul_zero, zero_add] at hn
  have ht := (Real.tendsto_exp_atBot.comp
    (hn.neg_mul_atTop (sub_neg.mpr hq) h.log_top)).const_mul C
  rw [mul_zero] at ht
  refine ht.congr fun n => ?_
  rw [Function.comp_apply, Real.rpow_def_of_pos (time_pos _), stretch, ← Real.exp_nat_mul]
  have he : ((k : ℝ) / curvature * (tilt (D n) (a n) ^ 2 / Real.log (time (D n))) +
      (q - 1)) * Real.log (time (D n)) =
      Real.log (time (D n)) * q + (k : ℝ) * (tilt (D n) (a n) ^ 2 / curvature) -
        Real.log (time (D n)) := by
    have hl := Real.log_pos (show 1 < time (D n) by
      unfold time; linarith only [strength_nonneg (D n)])
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hl.ne']
    ring
  rw [he, Real.exp_sub, Real.exp_add, Real.exp_log (time_pos _)]
  ring

theorem evidence_limit (hq : q < 1) :
    Tendsto (fun n => time (D n) ^ q *
      (evidence (D n) (tilt (D n) (a n)) - mass (tilt (D n) (a n)))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (h.stretch_limit hq 1 (size 1))
  filter_upwards [h.strength_top.eventually (eventually_ge_atTop 2)] with n hn
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (time_pos _) _), pow_one]
  exact mul_le_mul_of_nonneg_left (evidence_error (h.bounded n) hn _)
    (Real.rpow_pos_of_pos (time_pos _) _).le

theorem report_limit (hg : Observable g) (hf : ∀ n, Measurable (f n))
    (hb : ∀ n u, |f n u| ≤ |g u|) (hq : q < 1) :
    Tendsto (fun n => time (D n) ^ q * (report (D n) (tilt (D n) (a n)) (f n) -
      ∫ u, f n u ∂gaussianReal (tilt (D n) (a n)) 1)) atTop (𝓝 0) := by
  have he := h.stretch_limit zero_lt_one 1 (size 1)
  simp only [Real.rpow_zero, one_mul, pow_one] at he
  refine squeeze_zero_norm' ?_ (h.stretch_limit hq 2 (coeff g))
  filter_upwards [h.strength_top.eventually (eventually_ge_atTop 2),
    he.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn hm
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (time_pos _) _)]
  exact mul_le_mul_of_nonneg_left (hg.report_error (hf n) (hb n) (h.bounded n) hn hm)
    (Real.rpow_pos_of_pos (time_pos _) _).le

theorem report_zero (hg : Observable g) :
    Tendsto (fun n => report (D n) (tilt (D n) (a n)) g -
      ∫ u, g u ∂gaussianReal (tilt (D n) (a n)) 1) atTop (𝓝 0) := by
  simpa only [Real.rpow_zero, one_mul] using
    h.report_limit (f := fun _ => g) hg (fun _ => hg.measurable) (fun _ _ => le_rfl) zero_lt_one

end SublogScore
end Rati.SLT.DiscountProbe.Local
