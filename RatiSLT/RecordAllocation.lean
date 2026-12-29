/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.StrongRecord

/-! # Fisher information per sign increases with record length

At the pure population a rare individual affects the law of
all their signs together. Compare arbitrary allocations of
the same total number of signs at a given mismatch.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {m k n : ℕ} {d L : ℝ}
variable {V : Schedule} {i j : ℕ} {x a b : ℝ}

theorem power_gain (hx : 1 ≤ x) (m : ℕ) :
    x ^ m - 1 ≤ (m : ℝ) * (x ^ m * (x - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := zero_le_one.trans hx
    have he := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (Nat.le_succ m))
        (sub_nonneg.mpr hx)) (Nat.cast_nonneg (m + 1) (α := ℝ))
    refine le_trans ?_ he
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith only [ih]

theorem power_per_sign (hx : 1 ≤ x) (h : i ≤ j) :
    (j : ℝ) * (x ^ i - 1) ≤ (i : ℝ) * (x ^ j - 1) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hx hij) (sub_nonneg.mpr hx)) (Nat.cast_nonneg (α := ℝ) i)
    rw [Nat.cast_add, Nat.cast_one, pow_succ x j]
    linarith only [power_gain hx i, ht, ih]

theorem recordFisher_per_sign (h : i ≤ j) (d : ℝ) :
    (j : ℝ) * recordFisher i d ≤ (i : ℝ) * recordFisher j d := by
  simp only [recordFisher_eq]
  exact power_per_sign (le_add_of_nonneg_right (by positivity)) h

theorem recordFisher_allocate (h : i ≤ j) (he : m * i = k * j) (d : ℝ) :
    (m : ℝ) * recordFisher i d ≤ (k : ℝ) * recordFisher j d := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [show i = 0 by omega, recordFisher_eq]
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hj : 0 < (j : ℝ))).mp
  have ht : (m : ℝ) * i = (k : ℝ) * j := by exact_mod_cast he
  rw [mul_left_comm, mul_left_comm (j : ℝ) (k : ℝ)]
  refine (mul_le_mul_of_nonneg_left (recordFisher_per_sign h d) (Nat.cast_nonneg m)).trans_eq ?_
  rw [← mul_assoc, ht, mul_assoc]

end Rati.SLT.DiscountProbe.FreshPanel
