/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PathAccuracy

/-! # Polynomial accuracy of the normalized direct cost -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Filter
open scoped Topology
open ProbabilityTheory Observable

variable {D : Design} {a : (n : ℕ) → Fin n → Bool} {q : ℝ}

namespace SublogScore

variable (h : SublogScore D a)
include h

theorem square_accuracy (hq : q < 1) :
    Tendsto (fun n => time (D n) ^ q * (time (D n) * directCost (likelihood (D n) (a n)) -
      (1 + tilt (D n) (a n) ^ 2))) atTop (𝓝 0) := by
  simpa only [square_eq, normal_second] using
    h.report_limit (f := fun _ x => x ^ 2) Observable.square
      (fun _ => Observable.square.measurable) (fun _ _ => le_rfl) hq

theorem log_square_accuracy (p : ℕ) :
    Tendsto (fun n => Real.log (time (D n)) ^ p * (time (D n) *
      directCost (likelihood (D n) (a n)) - (1 + tilt (D n) (a n) ^ 2))) atTop (𝓝 0) := by
  have he := ((isLittleO_log_rpow_rpow_atTop (p : ℝ)
    (show (0 : ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp h.grow).mul
      (h.square_accuracy (by norm_num : (1 : ℝ)/2 < 1))
  rw [mul_zero] at he
  refine he.congr fun n => ?_
  rw [Function.comp_apply, Real.rpow_natCast, ← mul_assoc, div_mul_cancel₀ _
    (Real.rpow_pos_of_pos (time_pos _) _).ne']

theorem direct_accuracy (p : ℕ) :
    Tendsto (fun n => Real.log (Real.log (time (D n))) ^ p *
      (time (D n) * directCost (likelihood (D n) (a n)) -
        (1 + tilt (D n) (a n) ^ 2))) atTop (𝓝 0) := by
  have he := (h.log_square_accuracy p).abs
  rw [abs_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [h.log_top.eventually (eventually_ge_atTop 1)] with n hn
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (Real.log_nonneg hn), abs_of_pos (log_pos _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg hn)
    (Real.log_le_self (log_pos _).le) _) (abs_nonneg _)

end SublogScore

end Rati.SLT.DiscountProbe.Local
