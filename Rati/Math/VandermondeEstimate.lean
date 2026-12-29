/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Bounding polynomial coefficients by evaluations

The readout weights depend only on the distinct sampling nodes
and on the requested coefficient.
-/

@[expose] public section
noncomputable section
namespace Rati.Math
open Matrix

variable {n : ℕ} {v : Fin n → ℝ}

theorem vandermonde_readout (hv : Function.Injective v) (k : Fin n) :
    ∃ w : Fin n → ℝ, ∀ a : Fin n → ℝ, a k = ∑ i, w i * (∑ j, v i ^ j.val * a j) := by
  let V := vandermonde v
  have he : V⁻¹ * V = 1 := nonsing_inv_mul V
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hv))
  refine ⟨V⁻¹ k, fun a => ?_⟩
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h (j : Fin n) : ∑ i, V⁻¹ k i * v i ^ j.val = if k = j then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply, V, vandermonde_apply] using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A k j) he
  simp only [← Finset.sum_mul, h]
  simp

theorem vandermonde_bound (hv : Function.Injective v) (k : Fin n) :
    ∃ C > (0 : ℝ), ∀ a : Fin n → ℝ, a k ^ 2 ≤ C * ∑ i, (∑ j, v i ^ j.val * a j) ^ 2 := by
  obtain ⟨w, hw⟩ := vandermonde_readout hv k
  have hp : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨1 + ∑ i, w i ^ 2, by positivity, fun a => ?_⟩
  rw [hw a]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Squared error bound when every evaluation has a common
absolute error tolerance. -/
theorem vandermonde_stable (hv : Function.Injective v) (k : Fin n) :
    ∃ C > (0 : ℝ), ∀ (a y : Fin n → ℝ) (b : ℝ),
      (∀ i, |(∑ j, v i ^ j.val * a j) - y i| ≤ b) →
      a k ^ 2 ≤ C * (n * b ^ 2 + ∑ i, y i ^ 2) := by
  obtain ⟨C, hC, hu⟩ := vandermonde_bound hv k
  refine ⟨C * 2, by positivity, fun a y b h => (hu a).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have aux {x z : ℝ} (he : |x - z| ≤ b) : x ^ 2 ≤ 2 * (b ^ 2 + z ^ 2) := by
    have hs := sq_le_sq.mpr (he.trans (le_abs_self _))
    linarith only [hs, sq_nonneg (x - 2 * z)]
  apply (Finset.sum_le_sum fun i _ => aux (h i)).trans_eq
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem vandermonde_dual (hv : Function.Injective v) (k : Fin n) :
    ∃ w : Fin n → ℝ, ∀ j : Fin n, ∑ i, w i * v i ^ j.val = if j = k then 1 else 0 := by
  obtain ⟨w, hw⟩ := vandermonde_readout hv k
  refine ⟨w, fun j => ?_⟩
  simpa [eq_comm] using (hw (fun l => if l = j then 1 else 0)).symm

end Rati.Math
