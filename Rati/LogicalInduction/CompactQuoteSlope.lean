/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactQuoteSignalChains

/-!
# A convex price menu with an irrational normal

Use the cut at the positive square root of two. The menu consists
of rational rows with x + t y ≥ 1 throughout some interval straddling
this cut. Every rational direction can be priced at zero somewhere
on the menu, although the origin stays a positive distance away.
All definitions and proofs use rational arithmetic.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Slope

open Announcement BooleanFrontier
open Signal (row)
open Universal (FiniteUpside)

variable {a b t : ℚ} {p : Bool → ℚ} {q : Portfolio Bool ℚ}

def Lower (t : ℚ) := 0 ≤ t ∧ t^2 < 2

def Upper (t : ℚ) := 0 < t ∧ 2 < t^2

theorem ordered (lo : Lower a) (hi : Upper b) : a < b :=
  lt_of_not_ge fun le => hi.2.not_ge ((pow_le_pow_left₀ hi.1.le le 2).trans lo.2.le)

theorem avoid (t : ℚ) : (∃ a, Lower a ∧ t < a) ∨ ∃ b, Upper b ∧ b < t := by
  by_cases small : t < 1
  · exact .inl ⟨1, by norm_num [Lower], small⟩
  have pos : 0 < t := zero_lt_one.trans_le (le_of_not_gt small)
  have ne : t^2 ≠ 2 := by
    have irrational : ¬ IsSquare (2:ℚ) := by decide +kernel
    exact fun eq => irrational ⟨t, by rw [← eq, sq]⟩
  have gap := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  rcases lt_or_gt_of_ne ne with lt | gt
  · left
    refine ⟨4*t / (t^2 + 2), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_pow, div_lt_iff₀ (by positivity)]
      linarith only [gap]
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left lt pos]
  right
  refine ⟨(t^2 + 2) / (2*t), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_pow, lt_div_iff₀ (by positivity)]
    linarith only [gap]
  rw [div_lt_iff₀ (by positivity)]
  linarith only [gt]

def menu : Set (Bool → ℚ) :=
  {p | ∃ a b, Lower a ∧ Upper b ∧ ∀ t, a ≤ t → t ≤ b → 1 ≤ p false + t * p true}

theorem unit : row 1 0 ∈ menu :=
  ⟨1, 2, by norm_num [Lower], by norm_num [Upper], fun _ _ _ => by simp [row]⟩

theorem convex : Coverage.Mixes menu := by
  rintro _ ⟨k, f, α, fit, dist, rfl⟩
  choose a b lo hi bound using fit
  obtain ⟨i, _, left⟩ := exists_max_image univ a univ_nonempty
  obtain ⟨j, _, right⟩ := exists_min_image univ b univ_nonempty
  refine ⟨_, _, lo i, hi j, fun t l r => ?_⟩
  have h := Signal.lower_average (f := fun n => f n false + t * f n true) dist
    (fun n => bound n t ((left n (mem_univ _)).trans l) (r.trans (right n (mem_univ _))))
  simp only [mul_add, mul_left_comm (α _) t, sum_add_distrib, ← mul_sum] at h
  exact h

theorem orthogonal (t : ℚ) : ∃ y, row (-(t*y)) y ∈ menu := by
  rcases avoid t with ⟨a, lo, lt⟩ | ⟨b, hi, lt⟩
  · let y := 1 / (a-t)
    have pos : 0 < y := one_div_pos.mpr (sub_pos.mpr lt)
    refine ⟨y, a, 2, lo, by norm_num [Upper], fun u le _ => ?_⟩
    change 1 ≤ -(t*y) + u*y
    have eq : (a-t)*y = 1 := mul_one_div_cancel (sub_ne_zero.mpr lt.ne')
    linarith only [eq, mul_le_mul_of_nonneg_right le pos.le]
  let y := 1 / (t-b)
  have pos : 0 < y := one_div_pos.mpr (sub_pos.mpr lt)
  refine ⟨-y, 0, b, by norm_num [Lower], hi, fun u _ le => ?_⟩
  change 1 ≤ -(t * -y) + u * -y
  have eq : (t-b)*y = 1 := mul_one_div_cancel (sub_ne_zero.mpr lt.ne')
  linarith only [eq, mul_le_mul_of_nonneg_right le pos.le]

theorem free (q : Portfolio Bool ℚ) : ∃ p ∈ menu, Universal.value p q = 0 := by
  by_cases h : q false = 0
  · exact ⟨_, unit, by simp [Signal.amount, row, h]⟩
  obtain ⟨y, fit⟩ := orthogonal (q true / q false)
  refine ⟨_, fit, ?_⟩
  rw [Signal.amount]
  change q true * y + q false * -((q true / q false) * y) = 0
  field_simp
  ring

end Slope

end Rati.LogicalInduction.Compact
