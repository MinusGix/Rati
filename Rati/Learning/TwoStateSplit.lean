/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateCells

/-!
# Splitting columns at a prescribed position

A point of the posterior with mass w/2 occupies that much space
on the combined scale of location and cumulative probability.
A cut through the occupied interval takes a corresponding fraction
of the column. These fractions are monotone in the chosen position.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

variable {Y : Type*} [Fintype Y] (K : Channel Bool Y ℝ)

/-- Total weight at x, including tied columns. -/
def jump (x : ℝ) := ∑ y, if cut K y = x then weight K y else 0

theorem jump_nonneg (x : ℝ) : 0 ≤ jump K x :=
  Finset.sum_nonneg fun y _ => by split <;> simp [weight_nonneg]

theorem mass_jump (x : ℝ) :
    mass K x + jump K x = ∑ y, if cut K y ≤ x then weight K y else 0 := by
  rw [mass, jump, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> grind

theorem mass_jump_le (x : ℝ) : mass K x + jump K x ≤ 2 := by
  rw [mass_jump, ← weight_total K]
  exact Finset.sum_le_sum fun y _ => by split <;> simp [weight_nonneg]

theorem position_mem {x : ℝ} (h : x ∈ Icc 0 1) : position K x ∈ Icc 0 2 := by
  have a := mass_mono K h.1
  rw [mass_zero] at a
  unfold position
  constructor
  · linarith only [a, h.1]
  linarith only [h.2, mass_jump_le K x, jump_nonneg K x]

theorem position_lt_two (y : Y) : position K (cut K y) < 2 := by
  rcases (weight_nonneg K y).eq_or_lt with e | e
  · have h : cut K y = 0 := by rw [cut, show K false y + K true y = 0 from e.symm, div_zero]
    rw [h, position, mass_zero]
    norm_num
  have a : weight K y ≤ jump K (cut K y) := by
    unfold jump
    exact le_trans (by simp) (Finset.single_le_sum (f := fun z =>
      if cut K z = cut K y then weight K z else 0)
      (fun z _ => by split <;> simp [weight_nonneg]) (Finset.mem_univ y))
  unfold position
  linarith only [a, e, (cut_mem K y).2, mass_jump_le K (cut K y)]

theorem before {x z : ℝ} (h : x < z) : position K x + jump K x / 2 < position K z := by
  have e : mass K x + jump K x ≤ mass K z := by
    rw [mass_jump, mass]
    refine Finset.sum_le_sum fun y _ => ?_
    have := weight_nonneg K y
    split_ifs <;> grind
  unfold position
  linarith

/-- Proportion of a column at x to the left of position u.
Zero-width intervals are assigned by the first two branches. -/
def fraction (u x : ℝ) :=
  if u ≤ position K x then 0
  else if position K x + jump K x / 2 ≤ u then 1
  else (u - position K x) / (jump K x / 2)

theorem fraction_mem (u x : ℝ) : fraction K u x ∈ Icc 0 1 := by
  unfold fraction
  split_ifs with a b
  · exact left_mem_Icc.mpr zero_le_one
  · exact right_mem_Icc.mpr zero_le_one
  have p : 0 < jump K x / 2 := by linarith
  exact ⟨div_nonneg (by linarith) p.le, (div_le_one p).mpr (by linarith)⟩

theorem fraction_mono (x : ℝ) : Monotone fun u => fraction K u x := by
  intro u v h
  by_cases a : u ≤ position K x
  · exact (show fraction K u x = 0 from ite_eq_left a).le.trans (fraction_mem K v x).1
  by_cases b : position K x + jump K x / 2 ≤ v
  · have g : fraction K v x = 1 := by
      simp [fraction, not_le.mpr ((lt_of_not_ge a).trans_le h), b]
    exact (fraction_mem K u x).2.trans_eq g.symm
  have e := not_le.mpr ((lt_of_not_ge a).trans_le h)
  have f : ¬ position K x + jump K x / 2 ≤ u := fun p => b (p.trans h)
  simp only [fraction, ite_eq_right a, ite_eq_right b, ite_eq_right e, ite_eq_right f]
  exact div_le_div_of_nonneg_right (sub_le_sub_right h _)
    (div_nonneg (jump_nonneg K x) (by norm_num))

theorem fraction_zero (y : Y) : fraction K 0 (cut K y) = 0 := by
  simp [fraction, (position_mem K (cut_mem K y)).1]

theorem fraction_two (y : Y) : fraction K 2 (cut K y) = 1 := by
  have e : position K (cut K y) + jump K (cut K y) / 2 ≤ 2 := by
    unfold position
    linarith only [(cut_mem K y).2, mass_jump_le K (cut K y)]
  simp [fraction, (position_lt_two K y).not_ge, e]

theorem fraction_lt {u x : ℝ} (h : fraction K u x < 1) :
    u ≤ position K x + jump K x * fraction K u x / 2 := by
  unfold fraction at *
  split_ifs at h ⊢ with a b
  · simpa using a
  · exact (lt_irrefl _ h).elim
  have p : 0 < jump K x / 2 := by linarith
  rw [mul_comm (jump _ _), mul_div_assoc, div_mul_cancel₀ _ p.ne']
  linarith

theorem fraction_pos {u x : ℝ} (h : 0 < fraction K u x) :
    position K x + jump K x * fraction K u x / 2 ≤ u := by
  unfold fraction at *
  split_ifs at h ⊢ with a b
  · exact (lt_irrefl _ h).elim
  · simpa using b
  have p : 0 < jump K x / 2 := by linarith
  rw [mul_comm (jump _ _), mul_div_assoc, div_mul_cancel₀ _ p.ne']
  linarith

end Rati.Learning.Channel.TwoState.Storage
