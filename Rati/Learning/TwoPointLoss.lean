/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Minimax

/-!
# Two-point lower bounds for estimation

Le Cam's comparison for losses whose sum is bounded below pointwise.
The decision rule may be randomized and its outputs need not be one of
the two parameters being compared.
-/

namespace Rati.Learning
variable {Y A R : Type*} [Fintype Y] [Fintype A]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem sum_min_eq_one_sub_tvDist (p q : ProbDist Y R) :
    ∑ y, min (p y) (q y) = 1 - tvDist p q := by
  have he (y : Y) : min (p y) (q y) = p y - max (p y - q y) 0 := by
    rcases le_total (p y) (q y) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, p.sum_eq_one, tvDist_eq_sum_max]

/-- Two-point comparison in terms of the overlap of the data laws. -/
theorem two_point_loss (p q : ProbDist Y R) {f g : Y → R} {D : R}
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) (h : ∀ y, D ≤ f y + g y) :
    D * (1 - tvDist p q) ≤ p.expect f + q.expect g := by
  rw [← sum_min_eq_one_sub_tvDist, Finset.mul_sum, ProbDist.expect, ProbDist.expect,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mul_comm D]
  refine (mul_le_mul_of_nonneg_left (h y) (le_min (p.nonneg y) (q.nonneg y))).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf y))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (hg y))

private theorem two_point_max {x y D t : R} (h : (D / 2) * (1 - t) ≤ x + y) :
    D / 4 * (1 - t) ≤ max x y := by
  linarith only [h, le_max_left x y, le_max_right x y]

/-- Mean squared loss for an arbitrary real-valued estimate. -/
theorem two_point_square_loss (p q : ProbDist Y R) (u v : R) (est : Y → R) :
    (u - v) ^ 2 / 4 * (1 - tvDist p q) ≤
      max (p.expect fun y => (est y - u) ^ 2) (q.expect fun y => (est y - v) ^ 2) := by
  apply two_point_max
  exact two_point_loss p q (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun y => by nlinarith [sq_nonneg (2 * est y - u - v)])

/-- The same bound holds for a randomized decision with any finite set
of possible reports. -/
theorem two_point_square_loss_rand (p q : ProbDist Y R) (u v : R)
    (rule : Channel Y A R) (report : A → R) :
    (u - v) ^ 2 / 4 * (1 - tvDist p q) ≤
      max (p.expect fun y => (rule y).expect fun a => (report a - u) ^ 2)
        (q.expect fun y => (rule y).expect fun a => (report a - v) ^ 2) := by
  apply two_point_max
  have hn (y : Y) (t : R) : 0 ≤ (rule y).expect (fun a => (report a - t) ^ 2) :=
    ((rule y).expect_const 0).symm.le.trans ((rule y).expect_mono fun _ => sq_nonneg _)
  refine two_point_loss p q (fun y => hn y u) (fun y => hn y v) fun y => ?_
  rw [← ProbDist.expect_add]
  exact ((rule y).expect_const _).symm.le.trans
    ((rule y).expect_mono fun a => by nlinarith [sq_nonneg (2 * report a - u - v)])

end Rati.Learning
