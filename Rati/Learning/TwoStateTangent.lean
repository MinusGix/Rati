/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateSplit

/-!
# Approximating every binary guess with a split threshold

The threshold at position u is optimal at u minus half the
selected weight. The loss at any prior t is at most half the
squared distance between u and the position of t.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

variable {Y : Type*} [Fintype Y] (K : Channel Bool Y ℝ)

def selected (u : ℝ) := ∑ y, weight K y * fraction K u (cut K y)

theorem below {u : ℝ} {y : Y} (h : fraction K u (cut K y) < 1) :
    u - selected K u / 2 ≤ cut K y := by
  let S := Finset.univ.filter (fun z => fraction K u (cut K z) < 1)
  have hy : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  obtain ⟨a, ha, lo⟩ := Finset.exists_min_image S (cut K) ⟨y, hy⟩
  have p := fraction_lt K (Finset.mem_filter.mp ha).2
  have e : mass K (cut K a) + jump K (cut K a) * fraction K u (cut K a) ≤ selected K u := by
    rw [mass, jump, Finset.sum_mul, ← Finset.sum_add_distrib, selected]
    refine Finset.sum_le_sum fun z _ => ?_
    rcases lt_trichotomy (cut K z) (cut K a) with b | b | b
    · have g : 1 ≤ fraction K u (cut K z) := le_of_not_gt fun f =>
        b.not_ge (lo z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, f⟩))
      simp only [ite_eq_left b, ite_eq_right b.ne, zero_mul, add_zero]
      exact le_mul_of_one_le_right (weight_nonneg K z) g
    · simp [b]
    simp only [ite_eq_right b.not_gt, ite_eq_right b.ne', zero_mul, add_zero]
    exact mul_nonneg (weight_nonneg K z) (fraction_mem K _ _).1
  unfold position at p
  linarith only [lo y hy, p, e]

theorem above {u : ℝ} {y : Y} (h : 0 < fraction K u (cut K y)) :
    cut K y ≤ u - selected K u / 2 := by
  let S := Finset.univ.filter (fun z => 0 < fraction K u (cut K z))
  have hy : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  obtain ⟨a, ha, hi⟩ := Finset.exists_max_image S (cut K) ⟨y, hy⟩
  have p := fraction_pos K (Finset.mem_filter.mp ha).2
  have e : selected K u ≤ mass K (cut K a) + jump K (cut K a) * fraction K u (cut K a) := by
    rw [mass, jump, Finset.sum_mul, ← Finset.sum_add_distrib, selected]
    refine Finset.sum_le_sum fun z _ => ?_
    rcases lt_trichotomy (cut K z) (cut K a) with b | b | b
    · simp only [ite_eq_left b, ite_eq_right b.ne, zero_mul, add_zero]
      exact mul_le_of_le_one_right (weight_nonneg K z) (fraction_mem K _ _).2
    · simp [b]
    have g : fraction K u (cut K z) ≤ 0 := le_of_not_gt fun f =>
      b.not_ge (hi z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, f⟩))
    simp only [ite_eq_right b.not_gt, ite_eq_right b.ne', zero_mul, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (weight_nonneg K z) g
  unfold position at p
  linarith only [hi y hy, p, e]

theorem split_optimal (u : ℝ) (y : Y) :
    let v := u - selected K u / 2
    left K v y = line K v y * fraction K u (cut K y) := by
  intro v
  apply le_antisymm
  · apply max_le
    · rcases (fraction_mem K u (cut K y)).2.eq_or_lt with e | e
      · rw [e, mul_one]
      refine le_trans (mul_one _).symm.le (mul_le_mul_of_nonpos_left e.le ?_)
      rw [line_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (weight_nonneg K _) (sub_nonpos.mpr (below K e))
    rcases (fraction_mem K u (cut K y)).1.eq_or_lt with e | e
    · rw [← e, mul_zero]
    rw [line_eq]
    exact mul_nonneg (mul_nonneg (weight_nonneg K _) (sub_nonneg.mpr (above K e))) e.le
  rcases le_total 0 (line K v y) with h | h
  · exact (mul_le_of_le_one_right h (fraction_mem K _ _).2).trans (le_max_left _ _)
  exact (mul_nonpos_of_nonpos_of_nonneg h (fraction_mem K _ _).1).trans (le_max_right _ _)

theorem curve_support (t v : ℝ) :
    curve K t - curve K v ≤ mass K t * (t - v) := by
  change ∑ y, left K t y - ∑ y, left K v y ≤ _
  rw [← Finset.sum_sub_distrib, mass, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : cut K y < t
  · rw [ite_eq_left h, left, line_eq,
      max_eq_left (mul_nonneg (weight_nonneg K y) (sub_nonneg.mpr h.le))]
    have g : weight K y * (v - cut K y) ≤ left K v y := by rw [← line_eq]; exact le_max_left _ _
    linarith only [g]
  rw [ite_eq_right h, zero_mul, left_zero K (le_of_not_gt h), zero_sub]
  exact neg_nonpos.mpr (le_max_right _ _)

theorem tangent (u t : ℝ) :
    curve K t - ∑ y, line K t y * fraction K u (cut K y) ≤
      (position K t - u) ^ 2 / 2 := by
  let v := u - selected K u / 2
  have e : ∑ y, line K t y * fraction K u (cut K y) =
      curve K v + selected K u * (t - v) := by
    change _ = ∑ y, left K v y + _
    rw [selected, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h : left K v y = line K v y * fraction K u (cut K y) := split_optimal K u y
    rw [h, line_eq, line_eq]
    ring
  rw [e, position]
  have h := curve_support K t v
  dsimp only [v] at h ⊢
  nlinarith only [h, sq_nonneg (t - u + selected K u - mass K t / 2)]

end Rati.Learning.Channel.TwoState.Storage
