/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ThresholdLoss
import Rati.Learning.SampleVariance

/-!
# Choosing by the sign of an unbiased estimate

If the standard deviation is at most s, the threshold rule has
expected regret at most s/2. The loss is one-sided. Shifting the
center of the square towards the correct side pays for this gain.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Rati.Math Set

variable {Y W : Type*} [Fintype Y] {u : W → Bool → ℝ} {x : W} {s : ℝ}

/-- Shift by one standard deviation toward the optimal action
before applying the second moment bound. -/
theorem unbiased_regret (P : ProbDist Y ℝ) (z : Y → ℝ) (hs : 0 < s)
    (he : P.expect z = payoffGap u true false x)
    (hv : P.expect (fun y => (z y - P.expect z) ^ 2) ≤ s ^ 2) :
    P.expect (fun y => actionRegret u x (thresholdAction (z y))) ≤ s / 2 := by
  let g := payoffGap u true false x
  let a := if 0 ≤ g then g + s else g - s
  have hi (y) : 4*s * actionRegret u x (thresholdAction (z y)) ≤ (z y - a) ^ 2 := by
    by_cases h : 0 < actionRegret u x (thresholdAction (z y))
    swap
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)).trans (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (regret_abs_gap _ _ _) (by positivity : 0 ≤ 4*s)).trans ?_
    rcases threshold_mistake h with ⟨hg, hz⟩ | ⟨hg, hz⟩
    · change 0 < g at hg
      change 4*s * |g| ≤ _
      rw [abs_of_pos hg, show a = g+s from by simp [a, hg.le]]
      nlinarith only [sq_nonneg (g-s), sq_nonneg (z y),
        mul_nonpos_of_nonpos_of_nonneg hz.le (add_pos hg hs).le]
    change g < 0 at hg
    change 4*s * |g| ≤ _
    rw [abs_of_neg hg, show a = g-s from by simp [a, not_le.mpr hg]]
    nlinarith only [sq_nonneg (g+s), sq_nonneg (z y),
      mul_nonpos_of_nonneg_of_nonpos hz (show g-s ≤ 0 by linarith)]
  have hh := P.expect_mono hi
  rw [ProbDist.expect_const_mul, P.centered_second z a] at hh
  rw [P.centered_second z (P.expect z), sub_self, zero_pow (by decide), add_zero] at hv
  have h : (P.expect z - a) ^ 2 = s ^ 2 := by
    change P.expect z = g at he
    rw [he]
    unfold a
    split <;> ring
  exact le_of_mul_le_mul_left (by linarith only [hh, hv, h]) (by positivity : 0 < 4*s)

end Rati.Learning.Experiments
