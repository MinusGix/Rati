/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BernsteinCount
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# The error in a normalized layer count for a monomial
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Finset

variable {n j k : ℕ} {y : ℝ}

private theorem step (h : j < n) (e : (n : ℝ) * y = n - (k : ℝ)) :
    (n : ℝ) * (((n-(j+1)).choose k : ℝ) - y * ((n-j).choose k : ℝ)) =
      j * (((n-(j+1)).choose k : ℝ) - ((n-j).choose k : ℝ)) := by
  by_cases a : k ≤ n-j
  · have w := Nat.choose_mul_succ_eq (n-(j+1)) k
    rw [show n-(j+1)+1 = n-j by omega] at w
    have b := congrArg (Nat.cast : ℕ → ℝ) w
    push_cast [Nat.cast_sub a, Nat.cast_sub h.le] at b
    linear_combination b - ((n-j).choose k : ℝ) * e
  simp [Nat.choose_eq_zero_of_lt (not_le.mp a),
    Nat.choose_eq_zero_of_lt (show n-(j+1) < k by omega)]

theorem power_error (h : j ≤ n) (l : y ∈ Set.Icc (0 : ℝ) 1)
    (e : (n : ℝ) * y = n - (k : ℝ)) :
    |(n : ℝ) * (((n-j).choose k : ℝ) - n.choose k * y ^ j)| ≤ (j : ℝ)^2 * n.choose k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have s := step (Nat.lt_of_succ_le h) e
    have b := ih (by omega)
    let a : ℝ := (n-(j+1)).choose k
    let c : ℝ := (n-j).choose k
    let q : ℝ := n.choose k
    have ac : a ≤ c := Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
    have cq : c ≤ q := Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
    have u : |(j : ℝ) * (a - c)| ≤ j * q := by
      rw [abs_mul, Nat.abs_cast, abs_of_nonpos (sub_nonpos.mpr ac)]
      have : 0 ≤ a := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (by linarith only [this, cq]) (by positivity)
    have t : |y * ((n : ℝ) * (c - q * y ^ j))| ≤ (j : ℝ)^2 * q := by
      rw [abs_mul, abs_of_nonneg l.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) l.2).trans b
    have z : (n : ℝ) * (a - q * y ^ (j+1)) =
        j * (a - c) + y * ((n : ℝ) * (c - q * y ^ j)) := by
      rw [pow_succ, ← s]
      unfold a c q
      ring
    rw [z, Nat.cast_succ]
    have o : 0 ≤ q := Nat.cast_nonneg _
    have v := (abs_add_le _ _).trans (add_le_add u t)
    exact v.trans (by nlinarith only [o, mul_nonneg (Nat.cast_nonneg j) o])

def budget (P : ℤ[X]) : ℝ :=
  ∑ j ∈ range (P.natDegree + 1), |(P.coeff j : ℝ)| * (j : ℝ) ^ 2

/-- No division by small layer probabilities is required. -/
theorem layer_error {P : ℤ[X]} (h : P.natDegree ≤ n) (l : y ∈ Set.Icc (0 : ℝ) 1)
    (e : (n : ℝ) * y = n - (k : ℝ)) :
    |(n : ℝ) * ((layer n k P : ℝ) - n.choose k * aeval y P)| ≤ budget P * n.choose k := by
  rw [layer_short h, aeval_def, eval₂_eq_sum_range, budget, Int.cast_sum,
    Finset.mul_sum (a := (n.choose k : ℝ)), ← sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j b => ?_)
  have s := power_error ((Nat.le_of_lt_succ (mem_range.mp b)).trans h) l e
  simp only [Int.cast_mul, Int.cast_natCast, algebraMap_int_eq, Int.coe_castRingHom]
  convert mul_le_mul_of_nonneg_left s (abs_nonneg (P.coeff j : ℝ)) using 1
  · rw [← abs_mul]
    congr 1
    ring
  ring

end Rati.Condensation.Law.BitPoly
