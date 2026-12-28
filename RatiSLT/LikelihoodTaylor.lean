/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Local powers of a log likelihood

Compare the two Taylor expansions at scales s and 1. The quadratic
terms cancel, so normalization at 1 calibrates every nearby power.
-/

namespace Rati.SLT

private theorem third_order {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| * x ^ 2 := by
  have h := Real.exp_bound hx (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ] at h
  rw [← sq x] at h
  refine h.trans ?_
  linarith only [mul_nonneg (abs_nonneg x) (sq_nonneg x)]

theorem likelihood_taylor {s ε : ℝ} (hs : 0 < s) (he : 0 < ε) :
    ∃ a > (0 : ℝ), ∀ x : ℝ, |x| ≤ a →
      Real.exp (s * -x) ≤ 1 + s ^ 2 * (Real.exp (-x) - 1) +
        s * (s - 1) * x + ε * x ^ 2 := by
  have hp : 0 < s ^ 3 + s ^ 2 := by positivity
  refine ⟨min (min 1 (1 / s)) (ε / (s ^ 3 + s ^ 2)), by positivity, fun x hx => ?_⟩
  obtain ⟨⟨ha, hb⟩, hc⟩ := And.intro (le_min_iff.mp (le_min_iff.mp hx).1) (le_min_iff.mp hx).2
  have h₁ := (abs_le.mp (third_order (x := -x) (by simpa using ha))).1
  have h₂ := (abs_le.mp (third_order (x := s * -x) (by
    rw [abs_mul, abs_neg, abs_of_pos hs, mul_comm]
    exact (le_div_iff₀ hs).mp hb))).2
  rw [abs_neg] at h₁
  rw [abs_mul, abs_neg, abs_of_pos hs] at h₂
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (sq_nonneg s),
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hc) (sq_nonneg x)]

end Rati.SLT
