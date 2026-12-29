/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateCrossover

/-!
# Posterior positions in a two-state experiment

With equal prior weights, observation y has probability weight(y)/2
and posterior cut(y). Add to a location x all the probability
strictly below it. The resulting position ranges from 0 to 2.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

variable {Y : Type*} [Fintype Y] (K : Channel Bool Y ℝ)

def weight (y : Y) := K false y + K true y

theorem weight_nonneg (y : Y) : 0 ≤ weight K y :=
  add_nonneg ((K false).nonneg y) ((K true).nonneg y)

theorem weight_total : ∑ y, weight K y = 2 := by
  simp only [weight, Finset.sum_add_distrib, ProbDist.sum_eq_one]
  norm_num

def line (t : ℝ) (y : Y) := K false y * t - K true y * (1 - t)

theorem line_eq (t : ℝ) (y : Y) : line K t y = weight K y * (t - cut K y) := by
  have h : weight K y * cut K y = K true y := by
    rcases (weight_nonneg K y).eq_or_lt with e | e
    · rw [← e, zero_mul]
      unfold weight at e
      linarith only [e, (K false).nonneg y, (K true).nonneg y]
    exact mul_div_cancel₀ _ e.ne'
  rw [mul_sub, h, line, weight]
  ring

def left (t : ℝ) (y : Y) := max (line K t y) 0
theorem left_zero {y : Y} {t : ℝ} (h : t ≤ cut K y) : left K t y = 0 := by
  rw [left, line_eq]
  exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (weight_nonneg K y) (sub_nonpos.mpr h))

def mass (t : ℝ) := ∑ y, if cut K y < t then weight K y else 0

def position (t : ℝ) := t + mass K t / 2

theorem mass_zero : mass K 0 = 0 := by
  exact Finset.sum_eq_zero fun y _ => ite_eq_right (not_lt.mpr (cut_mem K y).1)

theorem mass_two : mass K 2 = 2 := by
  unfold mass
  exact (Finset.sum_congr rfl fun y _ =>
    ite_eq_left (lt_of_le_of_lt (cut_mem K y).2 (by norm_num : (1 : ℝ) < 2))).trans (weight_total K)

theorem mass_mono : Monotone (mass K) := by
  intro u t h
  apply Finset.sum_le_sum
  intro y _
  have := weight_nonneg K y
  split_ifs <;> grind

end Rati.Learning.Channel.TwoState.Storage
