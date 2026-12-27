/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Disclosure

/-!
# Ordering finite experiments with one silence symbol
-/

noncomputable section
namespace Rati.Learning.Channel

variable {Θ R : Type*} [Fintype Θ] [DecidableEq Θ] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] (s : Θ → R) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1)
  (t : Θ → R) (ht : ∀ x, 0 ≤ t x ∧ t x ≤ 1)

/-- Less silence on every input is exactly the Blackwell order,
except when silence itself identifies a unique input. In that case
the first experiment already gives perfect information. -/
theorem disclosure_order :
    (disclosure s hs).BlackwellDominates (disclosure t ht) ↔
      s ≤ t ∨ ∀ x y, s x ≠ 0 → s y ≠ 0 → x = y := by
  rw [disclosure_dominates_iff]
  constructor
  · rintro ⟨μ,h⟩
    by_cases k : ∀ z, μ (some z) = 0
    · have a : μ none = 1 := by simpa [Fintype.sum_option,k] using μ.sum_eq_one
      exact Or.inl fun x => by simpa [a] using h x none
    push Not at k
    obtain ⟨z,b⟩ := k
    have e : ∀ x, s x ≠ 0 → x = z := by
      intro x a
      by_contra ne
      have m : s x * μ (some z) ≤ 0 := by simpa [Ne.symm ne] using h x (some z)
      exact (mul_pos (lt_of_le_of_ne (hs x).1 (Ne.symm a))
        (lt_of_le_of_ne (μ.nonneg _) (Ne.symm b))).not_ge m
    exact Or.inr fun x y a b => (e x a).trans (e y b).symm
  rintro (k|k)
  · refine ⟨ProbDist.dirac none,fun x y => ?_⟩
    cases y
    · simpa using k x
    rename_i z
    simpa using (disclosure t ht x).nonneg (some z)
  by_cases h : ∀ x, s x = 0
  · exact ⟨ProbDist.dirac none,fun x y => by
      rw [h,zero_mul]
      exact (disclosure t ht x).nonneg y⟩
  push Not at h
  obtain ⟨z,e⟩ := h
  refine ⟨disclosure t ht z,fun x y => ?_⟩
  by_cases a : s x = 0
  · rw [a,zero_mul]
    exact (disclosure t ht x).nonneg y
  rw [k x z a e]
  exact mul_le_of_le_one_left ((disclosure t ht z).nonneg _) (hs z).2

end Rati.Learning.Channel
