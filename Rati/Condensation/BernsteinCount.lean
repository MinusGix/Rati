/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Counting words in each layer of constant Hamming weight
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Finset
variable {n j k : ℕ} {P : ℤ[X]}

/-- The probability of one particular word containing k false letters. -/
def atom (n k : ℕ) : ℤ[X] := (1 - X) ^ k * X ^ (n - k)

/-- The integer Bernstein coefficient before dividing by the
number of words in the layer. Here k counts false inputs. -/
def layer (n k : ℕ) (P : ℤ[X]) : ℤ :=
  ∑ j ∈ range (n+1), P.coeff j * ((n-j).choose k : ℤ)

theorem layer_one (n k : ℕ) : layer n k 1 = n.choose k := by
  simp [layer, coeff_one]

theorem layer_sub (n k : ℕ) (P R : ℤ[X]) :
    layer n k (P - R) = layer n k P - layer n k R := by
  simp only [layer, coeff_sub, sub_mul, sum_sub_distrib]

theorem layer_sum {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) (n k : ℕ) :
    layer n k (∑ i ∈ s, f i) = ∑ i ∈ s, layer n k (f i) := by
  simp only [layer, finsetSum_coeff, Finset.sum_mul]
  exact Finset.sum_comm

theorem layer_short (h : P.natDegree ≤ n) (k : ℕ) :
    layer n k P = ∑ j ∈ range (P.natDegree + 1), P.coeff j * ((n-j).choose k : ℤ) := by
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro i _ y
  simp [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by simp at y; omega)]

private theorem monomial_layers (h : j ≤ n) :
    (∑ k ∈ range (n+1), C ((n-j).choose k : ℤ) * atom n k) = X ^ j := by
  let a := fun k => C ((n-j).choose k : ℤ) * atom n k
  have s : ∑ k ∈ range (n-j+1), a k = ∑ k ∈ range (n+1), a k := by
    apply sum_subset (range_mono (by omega))
    intro k _ y
    simp [a, Nat.choose_eq_zero_of_lt (show n-j < k by simp at y; omega)]
  rw [← s]
  calc
    _ = ((1 - X) + X) ^ (n-j) * (X : ℤ[X]) ^ j := by
      rw [add_pow, Finset.sum_mul]
      apply sum_congr rfl
      intro k b
      rw [mem_range] at b
      have v : n-k = n-j-k+j := by omega
      simp only [a, atom, v, pow_add, map_natCast]
      ring
    _ = X ^ j := by simp

theorem layers (h : P.natDegree ≤ n) :
    (∑ k ∈ range (n+1), C (layer n k P) * atom n k) = P := by
  simp only [layer, map_sum, Finset.sum_mul, map_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h)).symm
  refine sum_congr rfl fun j v => ?_
  rw [← Finset.mul_sum, monomial_layers (Nat.le_of_lt_succ (mem_range.mp v))]

theorem layer_X_mul (n k : ℕ) (P : ℤ[X]) :
    layer (n+1) k (X * P) = layer n k P := by
  rw [layer, sum_range_succ']
  simp only [coeff_X_mul_zero, zero_mul, add_zero, coeff_X_mul, Nat.add_sub_add_right]
  rfl

theorem layer_top (h : n < k) (P : ℤ[X]) : layer n k P = 0 :=
  sum_eq_zero fun j _ => by simp [Nat.choose_eq_zero_of_lt (show n-j < k by omega)]

theorem layer_complement (h : P.natDegree ≤ n) (k : ℕ) :
    layer (n+1) k ((1 - X) * P) = if k = 0 then 0 else layer n (k-1) P := by
  rw [sub_mul, one_mul, layer_sub, layer_X_mul, layer, sum_range_succ,
    coeff_eq_zero_of_natDegree_lt (show P.natDegree < n+1 by omega), zero_mul, add_zero]
  cases k with
  | zero => simp [layer]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, layer, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show n+1-j = (n-j).succ by omega, Nat.choose_succ_succ, Nat.cast_add, mul_add,
      add_sub_cancel_right]

end Rati.Condensation.Law.BitPoly
