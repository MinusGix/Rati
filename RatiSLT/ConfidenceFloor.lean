/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceOrders

/-! # Extracting a finite confidence level from a miss probability

We allow the input probability to be zero. Truncation at exp(-U²)
makes the negative logarithm well defined. An order bound on the
resulting level implies that the truncation is eventually inactive.
-/

noncomputable section
namespace Rati.SLT.ConfidenceRadius
open MeasureTheory Set Filter SingularLearningTheory Asymptotics Real
open scoped Topology

variable {l m c : ℝ} {T U C : ℕ → ℝ}
variable {V F G : ℕ → ℝ}
variable {q : ℕ → ℝ}

def clipped (U q : ℕ → ℝ) (n : ℕ) := -log (max (q n) (exp (-(U n ^ 2))))

theorem exp_clipped (n : ℕ) :
    exp (-clipped U q n) = max (q n) (exp (-(U n ^ 2))) := by
  rw [clipped, neg_neg, exp_log (lt_of_lt_of_le (exp_pos _) (le_max_right _ _))]

theorem clipped_le (n : ℕ) : clipped U q n ≤ U n ^ 2 := by
  rw [← neg_le_neg_iff, ← exp_le_exp, exp_clipped]
  exact le_max_right _ _

theorem Moderate.clipped_level (h : Moderate T U) (ht : Tendsto T atTop atTop)
    (hq : ∀ᶠ n in atTop, q n ≤ exp (-(1 / 2 * U n))) :
    Moderate T (clipped U q) := by
  have hc : Tendsto (clipped U q) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (h.grows.const_mul_atTop (half_pos one_pos))
    filter_upwards [h.grows.eventually (eventually_ge_atTop 1), hq] with n hn hm
    rw [← neg_le_neg_iff, ← exp_le_exp, exp_clipped]
    refine max_le hm (exp_le_exp.mpr (neg_le_neg ?_))
    nlinarith only [hn]
  refine ⟨hc, ?_⟩
  have hs := h.slow.const_mul 2
  rw [mul_zero] at hs
  refine squeeze_zero' ?_ ?_ hs
  · filter_upwards [ht.eventually (eventually_ge_atTop 1), hc.eventually (eventually_ge_atTop 1)]
      with n hn hm
    exact div_nonneg (log_nonneg hm) (log_nonneg hn)
  filter_upwards [ht.eventually (eventually_ge_atTop 1), hc.eventually (eventually_gt_atTop 0)]
    with n hn hm
  have he := log_le_log hm (clipped_le n)
  rw [log_pow, Nat.cast_ofNat] at he
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (log_nonneg hn)

theorem miss_floor (ht : Tendsto U atTop atTop) (h : clipped U q =O[atTop] U) :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop, exp (-(b * U n)) ≤ q n := by
  obtain ⟨b, hb, hu⟩ := h.exists_pos
  refine ⟨b, hb, ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop b), hu.bound] with n hn he
  have hp := hb.trans hn
  rw [Real.norm_of_nonneg hp.le] at he
  have hm := exp_le_exp.mpr (neg_le_neg ((Real.le_norm_self _).trans he))
  rw [exp_clipped] at hm
  rcases le_max_iff.mp hm with ha|ha
  · exact ha
  have hh := neg_le_neg_iff.mp (exp_le_exp.mp ha)
  nlinarith only [hh, mul_lt_mul_of_pos_right hn hp]

end Rati.SLT.ConfidenceRadius
