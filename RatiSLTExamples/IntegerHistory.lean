/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryFit

/-!
# Two integer summaries of a retained history

The encoding uses only integer arithmetic. Multiply each weight by 2n,
round down, accumulate signed integers and round the total back to the
nearest integer. Both stages together cost at most one unit per count.
-/

namespace Rati.SLT.DiscountProbe.Ages

open BinaryRegression Contrast

def units (n : ℕ) (i : Fin n) := Nat.sqrt ((2 * n) ^ 2 / (i.val + 1))

def coefficient (n : ℕ) (j : Bool) (i : Fin n) : ℕ :=
  if j then (if i.val < n.sqrt then 0 else units n i)
  else (if i.val < cut n then units n i else 0)

def tally (n : ℕ) (a : Fin n → Bool) (j : Bool) : ℤ :=
  ∑ i, if a i then (coefficient n j i : ℤ) else -(coefficient n j i : ℤ)

def encode (n : ℕ) (a : Fin n → Bool) (j : Bool) : ℤ :=
  (tally n a j + n) / (2 * n : ℤ)

noncomputable section

variable {n : ℕ}

theorem units_bound (i : Fin n) :
    |(units n i : ℝ) - 2 * n * exposure n i| ≤ 1 := by
  have ht : (0 : ℝ) < i.val + 1 := by positivity
  have hl : units n i ^ 2 * (i.val + 1) ≤ (2 * n) ^ 2 := by
    rw [← Nat.le_div_iff_mul_le (Nat.succ_pos _), sq]
    exact Nat.sqrt_le _
  have hu : (2 * n) ^ 2 < (units n i + 1) ^ 2 * (i.val + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_sqrt' _)
  have he : (2 * n * exposure n i) ^ 2 = (2 * (n : ℝ)) ^ 2 / (i.val + 1) := by
    rw [mul_pow, exposure, cumulative, decay_sq, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_neg_one, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  have hp := exposure_pos i
  have h₁ : (units n i : ℝ) ≤ 2 * n * exposure n i := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), he, le_div_iff₀ ht]
    exact_mod_cast hl
  have h₂ : 2 * n * exposure n i < (units n i : ℝ) + 1 := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), he, div_lt_iff₀ ht]
    exact_mod_cast hu
  rw [abs_le]
  constructor <;> linarith

theorem coefficient_bound (j : Bool) (i : Fin n) :
    |(coefficient n j i : ℝ) - 2 * n * weights n j i| ≤ 1 := by
  cases j <;> simp only [coefficient, weights, late, early, Bool.false_eq_true, ite_true,
    ite_false] <;> split <;> first | exact units_bound i | norm_num

theorem tally_bound (a : Fin n → Bool) (j : Bool) :
    |(tally n a j : ℝ) - 2 * n * counts n a j| ≤ n := by
  unfold tally counts observe projection
  rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_) (by simp)
  intro i _
  have h := coefficient_bound j i
  rw [Pi.zero_apply, Real.tanh_zero, sub_zero, Int.cast_ite, Int.cast_neg, Int.cast_natCast,
    sign, ← mul_assoc]
  cases a i
  · simpa only [Bool.false_eq_true, ite_false, mul_neg_one, neg_sub_neg, abs_sub_comm] using h
  · simpa using h

theorem encode_bound (hn : 1 ≤ n) (a : Fin n → Bool) (j : Bool) :
    |(encode n a j : ℝ) - counts n a j| ≤ 1 := by
  have hp : (0 : ℤ) < 2 * n := by positivity
  have hl : (encode n a j : ℝ) * (2 * n) ≤ (tally n a j : ℝ) + n := by
    exact_mod_cast Int.ediv_mul_le (tally n a j + n) hp.ne'
  have hu : (tally n a j : ℝ) + n < ((encode n a j : ℝ) + 1) * (2 * n) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self (tally n a j + n) hp
  have ht := abs_le.mp (tally_bound a j)
  rw [abs_le]
  have hh : (0 : ℝ) < n := by positivity
  constructor <;> apply (mul_le_mul_iff_left₀ hh).mp <;> linarith only [hl, hu, ht.1, ht.2]

theorem counts_bound (a : Fin n → Bool) (j : Bool) : |counts n a j| ≤ n := by
  unfold counts observe projection
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_) (by simp)
  intro i _
  have he : |exposure n i| ≤ 1 := cumulative_bounded (by norm_num) _ _
  have hw : |weights n j i| ≤ 1 := by
    cases j <;> simp only [weights, late, early, Bool.false_eq_true, ite_true,
      ite_false] <;> split <;> first | exact he | norm_num
  cases h : a i <;> simpa [sign] using hw

theorem encode_mem (n : ℕ) (a : Fin n → Bool) (j : Bool) :
    |encode n a j| ≤ (n : ℤ) + 1 := by
  by_cases hn : n = 0
  · simp [hn, encode]
  have hh := abs_sub_abs_le_abs_sub (encode n a j : ℝ) (counts n a j)
  have he := encode_bound (by omega : 1 ≤ n) a j
  have hb : |(encode n a j : ℝ)| ≤ n + 1 := by linarith only [hh, he, counts_bound a j]
  exact_mod_cast hb

end

end Rati.SLT.DiscountProbe.Ages
