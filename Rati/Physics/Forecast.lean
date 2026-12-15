/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Forecasting through a local observation

Sites with the same signal must issue the same report. A site can be an occurrence
in a history, a future branch, or an externally scored event. Weights specify how
reports are evaluated. They need not count executions or sum to one.
-/

@[expose] public section

namespace Rati.Physics.Forecast

variable {E O P : Type} [Fintype E] (weight target : E → ℚ)

/-- Total squared error charged by the scoring circuit. -/
def loss (predict : E → ℚ) : ℚ :=
  ∑ e, weight e * (predict e - target e) ^ 2

/-- Weighted average on one information cell. The value on a zero-mass cell is arbitrary. -/
def mean (s : Finset E) : ℚ :=
  (∑ e ∈ s, weight e * target e) / ∑ e ∈ s, weight e

/-- A forecast may depend only on the available signal. -/
def fit [DecidableEq O] (read : E → O) (o : O) : ℚ :=
  mean weight target (Finset.univ.filter fun e => read e = o)

omit [Fintype E] in
private theorem centered (hw : ∀ e, 0 ≤ weight e) (s : Finset E) :
    ∑ e ∈ s, weight e * (mean weight target s - target e) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mean]
  by_cases h : (∑ e ∈ s, weight e) = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hw e)).mp h
    rw [h, zero_mul, Finset.sum_eq_zero (fun e he => by rw [hz e he, zero_mul]), sub_zero]
  · rw [mul_div_cancel₀ _ h, sub_self]

/-- Exact excess loss of an arbitrary report over the best local forecast.
The identity also covers signals with zero total weight. -/
theorem decomposition [DecidableEq O] (hw : ∀ e, 0 ≤ weight e)
    (read : E → O) (report : O → ℚ) :
    loss weight target (report ∘ read) =
      loss weight target (fit weight target read ∘ read) +
      loss weight (fit weight target read ∘ read) (report ∘ read) := by
  let m := fit weight target read
  have hcross : ∑ e, weight e * (m (read e) - target e) * (report (read e) - m (read e)) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e => Finset.mem_image_of_mem read)]
    apply Finset.sum_eq_zero
    intro o _
    let s := Finset.univ.filter fun e => read e = o
    calc
      _ = ∑ e ∈ s, weight e * (m o - target e) * (report o - m o) := by
        exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
      _ = 0 := by
        rw [← Finset.sum_mul]
        change (∑ e ∈ s, weight e * (mean weight target s - target e)) * _ = 0
        rw [centered weight target hw, zero_mul]
  unfold loss
  rw [← Finset.sum_add_distrib]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib, ← mul_zero (2 : ℚ), ← hcross, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Function.comp_apply, m]
  ring

theorem optimal [DecidableEq O] (hw : ∀ e, 0 ≤ weight e) (read : E → O) (report : O → ℚ) :
    loss weight target (fit weight target read ∘ read) ≤ loss weight target (report ∘ read) := by
  rw [decomposition weight target hw read report]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _))

/-- Information is worth exactly the squared change in fitted predictions.
This compares two externally scored forecasters on the same sites and weights. -/
theorem refinement_gain [DecidableEq O] [DecidableEq P] (hw : ∀ e, 0 ≤ weight e)
    (fine : E → O) (forget : O → P) :
    let coarse := forget ∘ fine
    let a := fit weight target coarse ∘ coarse
    let b := fit weight target fine ∘ fine
    loss weight target a - loss weight target b = loss weight b a := by
  dsimp only
  exact sub_eq_of_eq_add' (decomposition weight target hw fine
    (fit weight target (forget ∘ fine) ∘ forget))

/-- Two identical observations, followed by red (1) and blue (0) respectively.
For positive combined weight the optimum is unique even among unrestricted rational reports. -/
def pairLoss (r b p : ℚ) : ℚ := r * (p - 1)^2 + b * p^2

theorem pairLoss_gap (r b p : ℚ) (h : 0 < r + b) :
    pairLoss r b p - pairLoss r b (r / (r + b)) = (r + b) * (p - r / (r + b))^2 := by
  unfold pairLoss
  field_simp
  ring

theorem pairLoss_strict (r b p : ℚ) (h : 0 < r + b) (hp : p ≠ r / (r + b)) :
    pairLoss r b (r / (r + b)) < pairLoss r b p := by
  apply sub_pos.mp
  rw [pairLoss_gap r b p h]
  exact mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hp))

end Rati.Physics.Forecast
