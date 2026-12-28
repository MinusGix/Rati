/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RobustEstimate

/-!
# A test from finitely many contrasts

For fixed true predictors u and any collection of directions, use
the reciprocal sum of exponentials of squared centered scores. One
separating direction suffices to make the test small in expectation.
The reciprocal has a bound depending on the squared distance from u.
The directions need not be independent or orthogonal.
-/

noncomputable section
namespace Rati.SLT.BinaryRegression.Contrast

open Rati.Learning DiscountProbe Finset

variable {ι J : Type*} [Fintype ι] [Fintype J] {d : J → ι → ℝ} {t : ℝ}

def inflation (u : ι → ℝ) (d : J → ι → ℝ) (t : ℝ) (a : ι → Bool) :=
  ∑ j, Real.exp (projection u (d j) a ^ 2 / (8 * t))

def test (u : ι → ℝ) (d : J → ι → ℝ) (t : ℝ) (a : ι → Bool) :=
  (inflation u d t a)⁻¹

def Detects (u v : ι → ℝ) (d : J → ι → ℝ) (t h : ℝ) : Prop :=
  ∃ j, 16 * t * h ≤ (drift v (d j) - drift u (d j)) ^ 2

theorem inflation_pos [Nonempty J] (u : ι → ℝ) (d : J → ι → ℝ) (t : ℝ) (a : ι → Bool) :
    0 < inflation u d t a :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem test_pos [Nonempty J] (u : ι → ℝ) (d : J → ι → ℝ) (t : ℝ) (a : ι → Bool) :
    0 < test u d t a := inv_pos.mpr (inflation_pos _ _ _ _)

variable {u v : ι → ℝ} {h : ℝ} (ht : 0 < t) (hd : ∀ j, strength (d j) ≤ t)

include ht hd

omit [Fintype J] in
theorem Detects.le (he : Detects u v d t h) : 16 * h ≤ strength (v-u) := by
  obtain ⟨j, hj⟩ := he
  have hu := (drift_lipschitz v u (d j)).trans
    (mul_le_mul_of_nonneg_right (hd j) (strength_nonneg _))
  exact (mul_le_mul_iff_right₀ ht).mp (by linarith only [hj, hu])

variable [DecidableEq ι]

theorem Detects.accept (he : Detects u v d t h) :
    (law v).expect (test u d t) ≤ Real.exp (-h) * Real.sqrt 2 := by
  obtain ⟨j, hj⟩ := he
  have hi (a : ι → Bool) : test u d t a ≤
      Real.exp (-h) * Real.exp (projection v (d j) a ^ 2 / (4 * t)) := by
    have hb : Real.exp (projection u (d j) a ^ 2 / (8 * t)) ≤ inflation u d t a :=
      single_le_sum (f := fun i => Real.exp (projection u (d i) a ^ 2 / (8*t)))
        (fun _ _ => (Real.exp_pos _).le) (mem_univ j)
    refine (inv_anti₀ (Real.exp_pos _) hb).trans ?_
    rw [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
    have hs : projection u (d j) a =
        projection v (d j) a + (drift v (d j) - drift u (d j)) := by
      linarith only [projection_shift v (d j) a, projection_shift u (d j) a]
    rw [hs]
    field_simp
    linarith only [hj, sq_nonneg (2 * projection v (d j) a + drift v (d j) - drift u (d j)),
      sq_nonneg (projection v (d j) a)]
  refine ((law v).expect_mono hi).trans ?_
  rw [ProbDist.expect_const_mul]
  exact mul_le_mul_of_nonneg_left (projection_exp_square _ _ ht (hd j)) (Real.exp_pos _).le

theorem inflation_bound (u v : ι → ℝ) :
    (law v).expect (inflation u d t) ≤
      Fintype.card J * (Real.exp (strength (v-u) / 4) * Real.sqrt 2) := by
  unfold inflation
  rw [ProbDist.expect_sum _ (fun j a => Real.exp (projection u (d j) a ^ 2 / (8 * t)))]
  refine le_trans (b := ∑ _j : J, (Real.exp (strength (v-u) / 4) * Real.sqrt 2))
    (sum_le_sum fun j _ => ?_) (by simp)
  have hi (a : ι → Bool) : Real.exp (projection u (d j) a ^ 2 / (8 * t)) ≤
      Real.exp (strength (v-u) / 4) * Real.exp (projection v (d j) a ^ 2 / (4 * t)) := by
    have hs : projection u (d j) a =
        projection v (d j) a + (drift v (d j) - drift u (d j)) := by
      linarith only [projection_shift v (d j) a, projection_shift u (d j) a]
    have hu := (drift_lipschitz v u (d j)).trans
      (mul_le_mul_of_nonneg_right (hd j) (strength_nonneg _))
    rw [← Real.exp_add, Real.exp_le_exp, hs]
    field_simp
    linarith only [hu, sq_nonneg (projection v (d j) a - (drift v (d j) - drift u (d j)))]
  refine ((law v).expect_mono hi).trans ?_
  rw [ProbDist.expect_const_mul]
  exact mul_le_mul_of_nonneg_left (projection_exp_square _ _ ht (hd j)) (Real.exp_pos _).le

end Rati.SLT.BinaryRegression.Contrast
