/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EmpiricalFrequency

/-! # Two tail estimates from a change of probability

A bound on a weighted first moment gives a high-probability
upper bound under the original law if the inverse weight
is integrable with controlled expectation. A bound on the
second moment instead transfers a positive chance to that law.
-/

noncomputable section
namespace Rati.Learning.ProbDist

variable {Y : Type*} [Fintype Y] (Q : ProbDist Y ℝ) {z f : Y → ℝ} {a t : ℝ}

theorem chance_above_tilt (hz : ∀ y, 0 ≤ z y) (hf : ∀ y, 0 < f y)
    (ha : 0 < a) (ht : 0 < t) :
    Q.chance (fun y => t ≤ z y) ≤
      a * Q.expect (fun y => (f y)⁻¹) + Q.expect (fun y => z y * f y) / (a * t) := by
  rw [chance, ← expect_const_mul, div_eq_mul_inv, ← expect_mul_const, ← expect_add]
  apply expect_mono
  intro y
  have hp := hf y
  have hn := hz y
  split
  · rename_i h
    rcases le_total (f y) a with he | he
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [← div_eq_mul_inv, one_le_div hp]
      exact he
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← div_eq_mul_inv, one_le_div (by positivity), mul_comm a]
    exact mul_le_mul h he ha.le hn
  positivity

theorem chance_below_tilt (hz : ∀ y, 0 ≤ z y) (hf : ∀ y, 0 ≤ f y)
    (ha : 0 < a) (ht : 0 < t) :
    Q.expect f ≤ a * Q.expect (fun y => f y ^ 2) +
      Q.chance (fun y => z y ≤ t) / a + Q.expect (fun y => z y * f y) / t := by
  rw [chance, ← expect_const_mul, div_eq_mul_inv, ← expect_mul_const, div_eq_mul_inv,
    ← expect_mul_const, ← expect_add, ← expect_add]
  apply expect_mono
  intro y
  have hp := hf y
  have hn := hz y
  split
  · rw [one_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rcases le_total (f y) a⁻¹ with h | h
    · exact le_add_of_nonneg_of_le (by positivity) h
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [sq, ← mul_assoc]
    exact le_mul_of_one_le_left hp (by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ ha).mp h)
  rename_i h
  rw [zero_mul, add_zero, ← div_eq_mul_inv]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ ht, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge h) hp

end Rati.Learning.ProbDist
