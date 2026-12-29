/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Prefix sums over multiplicatively spaced indices
-/

@[expose] public section
namespace Rati.Math

variable {f : ℕ → ℝ} {q : ℕ} {C : ℝ}

theorem block_sum_le (h : ∀ i j, j < q → f (q * i + j) ≤ C * f i) (m : ℕ) :
    ∑ i ∈ Finset.range (q * m), f i ≤ (q * C) * ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
    refine add_le_add ih ?_
    have hu := Finset.sum_le_sum (s := Finset.range q) fun j hj =>
      h m j (Finset.mem_range.mp hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at hu
    exact hu

/-- If dilating the index by a fixed factor increases each term
by at most a constant factor, a fixed fraction of the prefix
already accounts for a constant fraction of its sum. -/
theorem dilated_sum_bound (hq : 0 < q) (hf : ∀ i, 0 ≤ f i) (hc : 0 < C)
    (h : ∀ i j, j < 2 * q → f (2 * q * i + j) ≤ C * f i) :
    ∃ K > (0 : ℝ), ∀ n, 1 + ∑ i ∈ Finset.range n, f i ≤
      K * (1 + ∑ i ∈ Finset.range (n / q), f i) := by
  have hn (r) : 0 ≤ ∑ i ∈ Finset.range r, f i := Finset.sum_nonneg fun i _ => hf i
  have hm {r s} (h' : r ≤ s) : ∑ i ∈ Finset.range r, f i ≤ ∑ i ∈ Finset.range s, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h') fun i _ _ => hf i
  let D := ((2 * q : ℕ) : ℝ) * C
  have hp : 0 < D := by unfold D; positivity
  refine ⟨1 + ∑ i ∈ Finset.range q, f i + D, by have := hn q; positivity, fun n => ?_⟩
  have hb := hn (n / q)
  rcases le_total n q with ht | ht
  · exact (add_le_add_right (hm ht) 1).trans ((le_add_of_nonneg_right hp.le).trans
      (le_mul_of_one_le_right (by have := hn q; positivity) (le_add_of_nonneg_right hb)))
  have ht' : q ≤ q * (n / q) := le_mul_of_one_le_right hq.le (Nat.div_pos ht hq)
  have hl : n ≤ 2 * q * (n / q) := by
    rw [mul_assoc]
    have := Nat.mod_lt n hq
    have := Nat.div_add_mod n q
    omega
  have hu : ∑ i ∈ Finset.range n, f i ≤ D * ∑ i ∈ Finset.range (n / q), f i :=
    (hm hl).trans (block_sum_le h _)
  rw [add_mul, mul_add D, mul_one]
  have ho := le_mul_of_one_le_right (show 0 ≤ 1 + ∑ i ∈ Finset.range q, f i by
    have := hn q
    positivity) (le_add_of_nonneg_right (a := (1 : ℝ)) hb)
  linarith only [ho, hu, hn q, hp]

end Rati.Math
