/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.UnitTail

/-! # Sample mean of a bounded, possibly biased score -/

noncomputable section
namespace Rati.Learning.ProbDist
open Real Set

variable {A : Type*} [Fintype A] (p : ProbDist A ℝ) (N : ℕ) [NeZero N]
  {t : A → ℝ} {l R b m ε : ℝ}

/-- The rate is controlled by the score range and the tolerance
remaining after accounting for deterministic bias. -/
theorem score_tail (hR : 0 < R) (ht : ∀ a, t a ∈ Icc l (l + R))
    (hb : |p.expect t - m| ≤ b) (hε : b ≤ ε) :
    (p.iid N).chance (fun w => ε ≤ |(empirical w).expect t - m|) ≤
      2 * exp (-2 * N * ((ε - b) / R) ^ 2) := by
  let f (a : A) := (t a - l) / R
  have hf (a) : f a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (ht a).1) hR.le,
      (div_le_one hR).mpr (by linarith [(ht a).2])⟩
  have he (q : ProbDist A ℝ) : q.expect f = (q.expect t - l) / R := by
    change q.expect (fun a => (t a - l) / R) = _
    have hh : q.expect (fun a => t a - l) = q.expect t - l := by
      rw [q.expect_sub, q.expect_const]
    rw [← hh]
    simp only [expect, ← mul_div_assoc, Finset.sum_div]
  have hr := div_nonneg (sub_nonneg.mpr hε) hR.le
  have hh := add_le_add (p.unit_upper hf N hr) (p.unit_lower hf N hr)
  rw [two_mul]
  refine le_trans (chance_mono _ ?_) ((chance_or _ _ _).trans hh)
  intro w hw
  rw [he, he, ← sub_div, ← sub_div, div_le_div_iff_of_pos_right hR,
    div_le_div_iff_of_pos_right hR]
  rw [le_abs] at hw
  rw [abs_le] at hb
  rcases hw with h | h
  · left
    linarith
  right
  linarith

end Rati.Learning.ProbDist
