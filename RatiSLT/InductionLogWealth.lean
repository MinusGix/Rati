/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionEvidence

/-!
# A fixed share tracks log optimal wealth

When the discounts are square summable, the difference between
log optimal capital and the cumulative profit from a single share
per day converges to a finite nonnegative constant.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Filter Finset
open scoped Topology

def excess (z : Pay) (n : ℕ) : ℝ := -Real.log (1 - missing z n) - missing z n

namespace Evidence

variable {z : Pay} (h : Evidence z)
include h

theorem excess_ge (n : ℕ) : 0 ≤ excess z n := by
  unfold excess
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr (h.lt_one n))]

theorem excess_le (n : ℕ) (hn : missing z n ≤ 1 / 2) :
    excess z n ≤ 2 * (missing z n)^2 := by
  have l := sub_pos.mpr (h.lt_one n)
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr l)
  rw [Real.log_inv] at a
  refine (sub_le_sub a (le_refl (missing z n))).trans ?_
  rw [sub_le_iff_le_add, sub_le_iff_le_add, inv_le_iff_one_le_mul₀ l]
  nlinarith [mul_nonneg (sq_nonneg (missing z n)) (sub_nonneg.mpr hn)]

theorem excess_sum (n : ℕ) :
    ∑ i ∈ range n, excess z i =
      Real.log (z 0 / z n) - profit (missing z) (fun _ => 1) n := by
  induction n with
  | zero => simp [profit, (h.pos 0).ne']
  | succ n ih =>
    rw [sum_range_succ, ih, profit_succ, excess, missing, sub_sub_cancel,
      Real.log_div (h.pos 0).ne' (h.pos n).ne', Real.log_div (h.pos (n+1)).ne' (h.pos n).ne',
      Real.log_div (h.pos 0).ne' (h.pos (n+1)).ne']
    ring

theorem summable_excess (hs : Summable (fun i => (missing z i) ^ 2)) :
    Summable (excess z) := by
  apply Summable.of_norm_bounded_eventually (hs.mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hs.tendsto_atTop_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with n hn
  rw [Real.norm_of_nonneg (h.excess_ge _)]
  exact h.excess_le n (by nlinarith)

theorem log_gap (hs : Summable (fun i => (missing z i) ^ 2)) :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto (fun n =>
      Real.log (z 0 / z n) - profit (missing z) (fun _ => 1) n) atTop (𝓝 a) := by
  refine ⟨∑' i, excess z i, tsum_nonneg h.excess_ge, ?_⟩
  exact ((h.summable_excess hs).hasSum.tendsto_sum_nat).congr
    fun n => h.excess_sum n

end Evidence

end Rati.SLT.Disclosure
