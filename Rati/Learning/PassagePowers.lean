/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PassageMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A power-tail criterion for finite moments of first passage
-/

noncomputable section
namespace Rati.Learning.Classification.PrefixEvent

open MeasureTheory Filter
open scoped ENNReal

variable {E : Type*} {p : ℝ}

private theorem fractional_step (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    min 1 p * (1 - r) ≤ 1 - r ^ p ∧ 1 - r ^ p ≤ max 1 p * (1 - r) := by
  have hs : -1 ≤ r - 1 := by linarith
  rcases le_total p 1 with h|h
  · rw [min_eq_right h, max_eq_left h]
    have he := rpow_one_add_le_one_add_mul_self hs hp.le h
    rw [add_comm 1 (r-1), sub_add_cancel] at he
    constructor <;> linarith only [he,Real.self_le_rpow_of_le_one hr hr' h]
  rw [min_eq_left h, max_eq_right h]
  have he := one_add_mul_self_le_rpow_one_add hs h
  rw [add_comm 1 (r-1), sub_add_cancel] at he
  constructor <;> linarith only [he,Real.rpow_le_self_of_le_one hr hr' h]

theorem step_bounds (hp : 0 < p) (n : ℕ) :
    min 1 p * (↑(n + 1) : ℝ) ^ (p - 1) ≤ step p n ∧
    step p n ≤ max 1 p * (↑(n + 1) : ℝ) ^ (p - 1) := by
  let t := (↑(n + 1) : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hn : (n : ℝ) ≤ t := by unfold t; norm_cast; omega
  have he : step p n = (1 - ((n : ℝ) / t) ^ p) * t ^ p := by
    rw [Real.div_rpow (by positivity) ht.le, sub_mul, div_mul_cancel₀ _ (by positivity), one_mul]
    rfl
  have hh (a : ℝ) : a * t ^ (p - 1) = a * (1 - (n : ℝ)/t) * t ^ p := by
    rw [Real.rpow_sub_one ht.ne', show 1 - (n : ℝ) / t = 1 / t by
      field_simp
      simp [t]]
    ring
  obtain ⟨hu,hv⟩ := fractional_step hp (r := (n : ℝ)/t) (by positivity) ((div_le_one ht).mpr hn)
  change min 1 p * t ^ (p - 1) ≤ _ ∧ _ ≤ max 1 p * t ^ (p - 1)
  rw [he,hh,hh]
  exact ⟨mul_le_mul_of_nonneg_right hu (by positivity),
    mul_le_mul_of_nonneg_right hv (by positivity)⟩

variable [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- For all positive orders, including fractional ones, the weights
may be replaced by powers of the deadline. -/
theorem moment_finite_iff (A : PrefixEvent E) (P : Measure (ℕ → E))
    [IsFiniteMeasure P] (hp : 0 < p) :
    A.moment P p ≠ ∞ ↔ Summable (fun n : ℕ =>
      (↑(n + 1) : ℝ) ^ (p - 1) * P.real {s | (n : WithTop ℕ) < A.first s}) := by
  rw [moment_finite_iff_step A P hp]
  constructor
  · intro h
    have hm : 0 < min 1 p := lt_min zero_lt_one hp
    refine (h.div_const (min 1 p)).of_nonneg_of_le
      (fun n => mul_nonneg (by positivity) measureReal_nonneg) fun n => ?_
    rw [le_div_iff₀ hm, mul_comm _ (min _ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (step_bounds hp n).1 measureReal_nonneg
  intro h
  refine (h.mul_left (max 1 p)).of_nonneg_of_le
    (fun n => mul_nonneg (step_nonneg hp n) measureReal_nonneg) fun n => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (step_bounds hp n).2 measureReal_nonneg

end Rati.Learning.Classification.PrefixEvent
