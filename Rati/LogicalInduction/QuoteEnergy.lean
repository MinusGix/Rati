/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.QuoteDistance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Portfolio bounds from an iterative quote critic

A unit portfolio witnessing an edge against every update forces the
final state's squared length to grow at least quadratically. An upper
bound on the same quantity converts this into a profit guarantee for
an average of the states before each update. The averaging algorithm
does not use the witness portfolio.
-/

public section

namespace Rati.LogicalInduction.QuoteDescent

open Finset

variable {J : Type} (step : (J → ℚ) → J → ℚ)

/-- Cumulative updates, starting at zero. -/
@[expose] def state : ℕ → J → ℚ
  | 0 => fun _ => 0
  | t + 1 =>
    let u := state t
    fun j => u j + step u j

/-- Use states 0 through T−1. The terminal state only enters the certificate. -/
@[expose] def portfolio (T : ℕ) (j : J) : ℚ :=
  (2 / (T : ℚ) ^ 2) * ∑ t ∈ range T, state step t j

theorem state_bound (small : ∀ u j, |step u j| ≤ 2) (t : ℕ) (j : J) :
    |state step t j| ≤ 2 * (t : ℚ) := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [state, Nat.cast_succ, mul_add, mul_one]
    exact (abs_add_le _ _).trans (add_le_add ih (small _ _))

/-- Every coordinate is bounded independently of the number of claims. -/
theorem portfolio_bound (small : ∀ u j, |step u j| ≤ 2) (T : ℕ) (pos : 0 < T)
    (j : J) : |portfolio step T j| ≤ 2 := by
  have sum_bound (t : ℕ) : |∑ s ∈ range t, state step s j| ≤ (t : ℚ) ^ 2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, Nat.cast_succ]
      exact (abs_add_le _ _).trans ((add_le_add ih (state_bound step small t j)).trans
        (by linarith))
  have ht := sq_pos_of_pos (Nat.cast_pos (α := ℚ) |>.mpr pos)
  rw [portfolio, abs_mul, abs_of_pos (div_pos zero_lt_two ht)]
  exact (mul_le_mul_of_nonneg_left (sum_bound T) (div_pos zero_lt_two ht).le).trans_eq
    (div_mul_cancel₀ _ ht.ne')

variable [Fintype J]

@[expose] def energy (u : J → ℚ) : ℚ := ∑ j, (u j) ^ 2

/-- The normalized terminal energy bounds any uniform squared edge. -/
theorem energy_lower [Nonempty J] (h : J → ℚ) (d : ℚ) (norm : ∑ j, |h j| ≤ 1)
    (edge : ∀ u, d ≤ ∑ j, h j * step u j) (T : ℕ) (pos : 0 < T) :
    (max 0 d) ^ 2 ≤ energy (state step T) / (T : ℚ) ^ 2 := by
  have cumulative (t : ℕ) : (t : ℚ) * d ≤ ∑ j, h j * state step t j := by
    induction t with
    | zero => simp [state]
    | succ t ih =>
      simp only [state, Nat.cast_succ, add_mul, one_mul, mul_add, sum_add_distrib]
      exact add_le_add ih (edge _)
  obtain ⟨j, hj, largest⟩ := univ.exists_max_image (fun k => |state step T k|) univ_nonempty
  have bound := QuoteDistance.exposure_le (v := state step T) (P := fun _ => 0)
    (ε := |state step T j|) norm (fun k => by simpa using largest k (mem_univ k))
  simp only [sub_zero] at bound
  have ht : (0 : ℚ) < T := Nat.cast_pos.mpr pos
  have le : (T : ℚ) * max 0 d ≤ |state step T j| := by
    rw [mul_max_of_nonneg _ _ ht.le, mul_zero]
    exact max_le (abs_nonneg _) ((cumulative T).trans ((le_abs_self _).trans bound))
  have sq := pow_le_pow_left₀ (mul_nonneg ht.le (le_max_left _ _)) le 2
  rw [sq_abs] at sq
  rw [le_div_iff₀ (sq_pos_of_pos ht), mul_comm, ← mul_pow]
  exact sq.trans (single_le_sum (fun _ _ => sq_nonneg _) hj)

private theorem energy_step (v y : J → ℚ) (small : ∀ u j, |step u j| ≤ 2)
    (reg : ∀ u, ∑ j, u j * step u j ≤ (∑ j, u j * (v j - y j)) + 1 + (Fintype.card J : ℚ))
    (u : J → ℚ) :
    energy (fun j => u j + step u j) ≤
      energy u + 2 * (∑ j, u j * (v j - y j)) + (6 * (Fintype.card J : ℚ) + 2) := by
  have square : energy (step u) ≤ (Fintype.card J : ℚ) * 4 := by
    calc
      _ ≤ ∑ _j : J, (2 : ℚ) ^ 2 := sum_le_sum fun j _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (small u j) 2
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have update : energy (fun j => u j + step u j) =
      energy u + 2 * (∑ j, u j * step u j) + energy (step u) := by
    unfold energy
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [update, square, reg u]

/-- The quadratic cost of each update is at most 4 per coordinate.
The comparison inequality contributes another 2 per coordinate and
a fixed 2. Summing gives a certificate at every positive horizon. -/
theorem energy_upper (v y : J → ℚ) (small : ∀ u j, |step u j| ≤ 2)
    (reg : ∀ u, ∑ j, u j * step u j ≤ (∑ j, u j * (v j - y j)) + 1 + (Fintype.card J : ℚ))
    (T : ℕ) (pos : 0 < T) :
    energy (state step T) / (T : ℚ) ^ 2 ≤
      (∑ j, portfolio step T j * (v j - y j)) + (6 * (Fintype.card J : ℚ) + 2) / (T : ℚ) := by
  let gain := fun t => ∑ j, state step t j * (v j - y j)
  let c : ℚ := 6 * (Fintype.card J : ℚ) + 2
  have cumulative (t : ℕ) :
      energy (state step t) ≤ 2 * (∑ s ∈ range t, gain s) + (t : ℚ) * c := by
    induction t with
    | zero => simp [state, energy]
    | succ t ih =>
      rw [state, sum_range_succ, Nat.cast_succ]
      apply (energy_step step v y small reg (state step t)).trans
      change energy (state step t) + 2 * gain t + c ≤ _
      linarith only [ih]
  have total : (∑ j, portfolio step T j * (v j - y j)) =
      (2 / (T : ℚ) ^ 2) * ∑ t ∈ range T, gain t := by
    unfold gain
    rw [sum_comm (s := range T), mul_sum]
    exact sum_congr rfl fun _ _ => by rw [portfolio, mul_assoc, sum_mul]
  have ht : (0 : ℚ) < T := Nat.cast_pos.mpr pos
  rw [total, div_mul_eq_mul_div]
  apply (div_le_div_of_nonneg_right (cumulative T) (sq_nonneg (T : ℚ))).trans_eq
  rw [add_div, pow_two, mul_div_mul_left _ _ ht.ne']

/-- A persistent unit-portfolio edge forces the computed portfolio to
earn at least the squared positive edge, up to the finite-horizon error. -/
theorem energy_bound [Nonempty J] (h v y : J → ℚ) (d : ℚ)
    (norm : ∑ j, |h j| ≤ 1) (edge : ∀ u, d ≤ ∑ j, h j * step u j)
    (small : ∀ u j, |step u j| ≤ 2)
    (reg : ∀ u, ∑ j, u j * step u j ≤ (∑ j, u j * (v j - y j)) + 1 + (Fintype.card J : ℚ))
    (T : ℕ) (pos : 0 < T) :
    (max 0 d) ^ 2 ≤
      (∑ j, portfolio step T j * (v j - y j)) + (6 * (Fintype.card J : ℚ) + 2) / (T : ℚ) :=
  (energy_lower step h d norm edge T pos).trans (energy_upper step v y small reg T pos)

end Rati.LogicalInduction.QuoteDescent
