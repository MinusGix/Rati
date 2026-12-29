/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RatioMoment
import RatiSLT.SegmentExposure

/-! # All likelihood moments of a reflected logit record

The kth power of the likelihood ratio tilts the sign
parameter from d to (1 - 2k)d. Product moments apply within
a single record from either pure population.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {m k n : ℕ} {d L : ℝ}

theorem choice_cosh (z : ℝ) (b : Bool) :
    choice z b = exp (sign b * z) / (2 * cosh z) := by
  simp [choice, sign, cosh_eq]
  ring

theorem reflected_ratio (d : ℝ) (b : Bool) :
    choice (-d) b / choice d b = exp (-(2 * sign b * d)) := by
  rw [choice_cosh, choice_cosh, cosh_neg, div_div_div_cancel_right₀ (by
    have := cosh_pos d
    positivity), ← exp_sub]
  congr 1
  ring

theorem reflected_cell (d : ℝ) (k : ℕ) (b : Bool) :
    choice d b * (choice (-d) b / choice d b) ^ k =
      cosh ((1 - 2 * k) * d) / cosh d * choice ((1 - 2 * k) * d) b := by
  rw [reflected_ratio, ← exp_nat_mul, choice_cosh, choice_cosh, div_mul_eq_mul_div,
    ← exp_add, show sign b * d + ↑k * -(2 * sign b * d) =
      sign b * ((1 - 2 * k) * d) by ring]
  have := cosh_pos d
  have := cosh_pos ((1 - 2 * k) * d)
  field_simp

theorem reflected_moment (d : ℝ) (k : ℕ) :
    ratioMoment (choice d) (choice (-d)) k = cosh ((1 - 2 * k) * d) / cosh d := by
  simp only [ratioMoment, ProbDist.expect, reflected_cell, ← Finset.mul_sum,
    ProbDist.sum_eq_one, mul_one]

theorem record_moment (m k : ℕ) (d : ℝ) :
    ratioMoment ((records m d).population (point high))
      ((records m d).population (point low)) k =
        (cosh ((1 - 2 * k) * d) / cosh d) ^ m := by
  rw [records_point, records_point, show high.val = 1 from rfl, show low.val = -1 from rfl,
    mul_one, mul_neg_one, ratioMoment_iid, reflected_moment]

theorem record_moment_bound (m k : ℕ) (d : ℝ) :
    ratioMoment ((records m d).population (point high))
      ((records m d).population (point low)) k ≤
        exp ((1 - 2 * k) ^ 2 / 2 * info m d) := by
  rw [record_moment, show (1 - 2 * (k : ℝ)) ^ 2 / 2 * info m d =
    (m : ℝ) * (((1 - 2 * k) * d) ^ 2 / 2) by unfold info; ring, exp_nat_mul]
  exact pow_le_pow_left₀ (div_pos (cosh_pos _) (cosh_pos _)).le
    ((div_le_self (cosh_pos _).le (one_le_cosh d)).trans (cosh_le_exp_half_sq _)) m

end Rati.SLT.DiscountProbe.FreshPanel
