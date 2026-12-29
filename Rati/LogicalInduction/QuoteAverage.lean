/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.QuoteStep
public import Rati.LogicalInduction.QuoteEnergy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Certifying the average prediction from the terminal state

The actual row predictions average to a single probability mixture.
The terminal state records cumulative error after clipping, so its
energy bounds the squared excess error on every coordinate. Neither
statement needs a closest point or a bound on the input quotes.
-/

public section

namespace Rati.LogicalInduction.QuoteDescent

open Finset

variable {m k : ℕ} (rule : Blend) (A : Fin (m + 1) → Fin (k + 1) → ℚ)
  (v : Fin (k + 1) → ℚ) (τ : ℚ) (T : ℕ)

/-- Average the predictions made just before updates 1 through T. -/
@[expose] def average (j : Fin (k + 1)) : ℚ :=
  (∑ t ∈ range T, prediction rule A (state (step rule A v τ) t) j) / (T : ℚ)

/-- One mixture of rows represents all coordinates simultaneously. -/
theorem average_mixture (pos : 0 < T) :
    ∃ w : Fin (m + 1) → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, average rule A v τ T j = ∑ i, w i * A i j := by
  have ht : (0 : ℚ) < T := Nat.cast_pos.mpr pos
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice fun t =>
    mixture rule A (state (step rule A v τ) t)
  refine ⟨fun i => (∑ t ∈ range T, w t i) / (T : ℚ),
    fun i => div_nonneg (sum_nonneg fun t _ => (hw t).1 i) ht.le, ?_, fun j => ?_⟩
  · rw [← sum_div, sum_comm]
    simp only [fun t => (hw t).2.1, sum_const, card_range, nsmul_eq_mul, mul_one,
      div_self ht.ne']
  · simp only [average, fun t => (hw t).2.2.1 j, div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]

/-- Any error beyond the tolerated amount is bounded, after squaring,
by the normalized energy of the final state. -/
theorem average_error (nonneg : 0 ≤ τ) (pos : 0 < T) (j : Fin (k + 1)) :
    (max 0 (|v j - average rule A v τ T j| - τ)) ^ 2 ≤
      energy (state (step rule A v τ) T) / (T : ℚ) ^ 2 := by
  have ht : (0 : ℚ) < T := Nat.cast_pos.mpr pos
  let u := state (step rule A v τ)
  have updates (n : ℕ) : ∑ t ∈ range n, step rule A v τ (u t) j = u n j := by
    induction n with
    | zero => simp [u, state]
    | succ n ih =>
      rw [sum_range_succ, ih]
      rfl
  have residual : (T : ℚ) * (v j - average rule A v τ T j) =
      u T j + ∑ t ∈ range T, τ * clip (u t j) := by
    have e := updates T
    simp only [step, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at e
    rw [average, mul_sub, mul_div_cancel₀ _ ht.ne']
    exact sub_eq_iff_eq_add.mp e
  have correction : |∑ t ∈ range T, τ * clip (u t j)| ≤ (T : ℚ) * τ := by
    calc
      _ ≤ ∑ t ∈ range T, |τ * clip (u t j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range T, τ := sum_le_sum fun t _ => by
        rw [abs_mul, abs_of_nonneg nonneg]
        exact mul_le_of_le_one_right nonneg (abs_le.mpr
          ⟨le_max_left .., max_le (by decide) (min_le_left ..)⟩)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have bound := (congrArg abs residual).trans_le
    ((abs_add_le _ _).trans (add_le_add le_rfl correction))
  rw [abs_mul, abs_of_pos ht] at bound
  have le : (T : ℚ) * max 0 (|v j - average rule A v τ T j| - τ) ≤ |u T j| := by
    rw [mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub]
    exact max_le (abs_nonneg _) (sub_le_iff_le_add.mpr bound)
  have sq := pow_le_pow_left₀ (mul_nonneg ht.le (le_max_left _ _)) le 2
  rw [sq_abs] at sq
  rw [le_div_iff₀ (sq_pos_of_pos ht), mul_comm, ← mul_pow]
  exact sq.trans (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j))

end Rati.LogicalInduction.QuoteDescent
