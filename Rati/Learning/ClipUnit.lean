/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

/-! # Clipping a real score to a probability -/

@[expose] public section
noncomputable section
namespace Rati.Learning
open Set

def clipUnit (x : ℝ) := max 0 (min x 1)

theorem clipUnit_mem (x : ℝ) : clipUnit x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clipUnit_eq (hx : x ∈ Icc (0 : ℝ) 1) : clipUnit x = x := by
  rw [clipUnit, min_eq_left hx.2, max_eq_right hx.1]

theorem clipUnit_above (x : ℝ) : clipUnit x - x ≤ max 0 (-x) := by
  rw [clipUnit, ← max_sub_sub_right]
  exact max_le (show 0 - x ≤ max 0 (-x) by simp)
    ((sub_nonpos.mpr (min_le_left x 1)).trans (le_max_left 0 (-x)))

theorem clipUnit_below (x : ℝ) : x - clipUnit x ≤ max 0 (x - 1) := by
  refine (sub_le_sub_left (le_max_right 0 (min x 1)) x).trans ?_
  rcases le_total x 1 with hx|hx
  · simp [min_eq_left hx]
  rw [min_eq_right hx]
  exact le_max_right _ _

end Rati.Learning
