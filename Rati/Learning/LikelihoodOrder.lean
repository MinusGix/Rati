/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductComparison

/-! # Partial likelihood order of observations

An observation y ranks above x when its likelihood relative
to x strictly increases with the parameter. A family is ordered
if all statistics respecting these comparisons have increasing
means. Tied or incomparable observations need no tie rule.
-/

noncomputable section
namespace Rati.Learning.LikelihoodOrder
open Finset Function

variable {T A R : Type*} [Fintype A] [LinearOrder T]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : T → ProbDist A R} {x y : A}

def Before (P : T → ProbDist A R) (x y : A) : Prop :=
  ∀ u v, u < v → P u y * P v x < P u x * P v y

def Ordered (P : T → ProbDist A R) : Prop :=
  ∀ f : A → R, (∀ x y, Before P x y → f x ≤ f y) → Monotone fun t => (P t).expect f

omit [IsStrictOrderedRing R] in
theorem mean_diff (p q : ProbDist A R) (f : A → R) :
    ∑ x, ∑ y, p x * q y * (f y - f x) = q.expect f - p.expect f := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change p.expect (fun x => q.expect (fun y => f y - f x)) = _
  simp only [ProbDist.expect_sub, ProbDist.expect_const]

theorem mean_le (p q : ProbDist A R) (f : A → R)
    (h : ∀ x y, p y * q x < p x * q y → f x ≤ f y) :
    p.expect f ≤ q.expect f := by
  have hs (x y : A) : p y * q x * (f y - f x) ≤ p x * q y * (f y - f x) := by
    rcases lt_trichotomy (p y * q x) (p x * q y) with ht|ht|ht
    · exact mul_le_mul_of_nonneg_right ht.le (sub_nonneg.mpr (h x y ht))
    · exact le_of_eq (by rw [ht])
    exact mul_le_mul_of_nonpos_right ht.le (sub_nonpos.mpr (h y x ht))
  have hh := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hs x y
  simp_rw [mul_comm (p _) (q _)] at hh
  rw [mean_diff q p] at hh
  simp_rw [mul_comm (q _) (p _)] at hh
  rw [mean_diff p q] at hh
  linarith

theorem ordered_of_cross
    (h : ∀ u v, u < v → ∀ x y, P u y * P v x < P u x * P v y → Before P x y) :
    Ordered P := by
  intro f hf u v huv
  rcases huv.eq_or_lt with he|he
  · exact le_of_eq (by rw [he])
  exact mean_le _ _ f fun x y hh => hf _ _ (h u v he x y hh)

end Rati.Learning.LikelihoodOrder
