/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductVariance
import Rati.Learning.ProductError

/-! # Centering square and fourth moment estimates

Raw moments bound centered moments without any support
or common bound on the observations. The same fourth
moment estimate also controls the fourth cumulant.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Finset Real

variable {A : Type*} [Fintype A]

theorem centralSecond_eq (p : ProbDist A ℝ) (f : A → ℝ) :
    p.centralMoment f 2 = p.expect (fun x => f x ^ 2) - p.expect f ^ 2 := by
  simp only [centralMoment, p.centered_second f, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]

theorem centralSecond_le (p : ProbDist A ℝ) (f : A → ℝ) :
    p.centralMoment f 2 ≤ p.expect (fun x => f x ^ 2) :=
  (p.centralSecond_eq f).trans_le (sub_le_self _ (sq_nonneg _))

theorem sq_mean_le (p : ProbDist A ℝ) (f : A → ℝ) :
    p.expect f ^ 2 ≤ p.expect (fun x => f x ^ 2) :=
  sub_nonneg.mp ((p.second_nonneg f).trans_eq (p.centralSecond_eq _))

theorem fourth_mean_le (p : ProbDist A ℝ) (f : A → ℝ) :
    p.expect f ^ 4 ≤ p.expect (fun x => f x ^ 4) := by
  simp only [show ∀ a : ℝ, a ^ 4 = (a ^ 2) ^ 2 by intro; ring]
  exact (pow_le_pow_left₀ (sq_nonneg _) (p.sq_mean_le f) 2).trans (p.sq_mean_le _)

theorem fourth_sub_le (x y : ℝ) : (x - y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by linarith only [sq_nonneg (x + y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (x ^ 2 - y ^ 2)]

theorem centralFourth_le (p : ProbDist A ℝ) (f : A → ℝ) :
    p.centralMoment f 4 ≤ 16 * p.expect (fun x => f x ^ 4) := by
  have h := p.expect_mono fun x => fourth_sub_le (f x) (p.expect f)
  rw [expect_const_mul, expect_add, expect_const] at h
  exact h.trans (by linarith only [p.fourth_mean_le f])

theorem fourthCumulant_le (p : ProbDist A ℝ) (f : A → ℝ) :
    p.fourthCumulant f ≤ 16 * p.expect (fun x => f x ^ 4) :=
  (sub_le_self _ (by positivity : 0 ≤ 3 * p.centralMoment f 2 ^ 2)).trans
    (p.centralFourth_le _)


theorem abs_expect_le (p : ProbDist A ℝ) (f : A → ℝ) :
    |p.expect f| ≤ p.expect (fun x => |f x|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine sum_congr rfl fun x _ => ?_
  rw [abs_mul, abs_of_nonneg (p.nonneg x)]

end Rati.Learning.ProbDist
