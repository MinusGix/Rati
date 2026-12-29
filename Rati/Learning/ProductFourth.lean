/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FourthCumulant

/-! # Fourth moments of independent heterogeneous sums

The fourth cumulant adds exactly. Dropping a sum of
nonnegative squares gives a fourth moment bound with no
factor depending on the number of observations.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Finset

variable {A I R : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
theorem centralMoment_shift (p : ProbDist A R) (f : A → R) (c : R) (d : ℕ) :
    p.centralMoment (fun x => f x - c) d = p.centralMoment f d := by
  simp only [centralMoment, expect_sub, expect_const, sub_sub_sub_cancel_right]

omit [IsStrictOrderedRing R] in
theorem fourthCumulant_shift (p : ProbDist A R) (f : A → R) (c : R) :
    p.fourthCumulant (fun x => f x - c) = p.fourthCumulant f := by
  simp only [fourthCumulant, centralMoment_shift]

theorem centered_fourthCumulant_pi (p : ∀ i, ProbDist (Y i) R) (f : ∀ i, Y i → R)
    (h : ∀ i, (p i).expect (f i) = 0) (s : Finset I) :
    (pi p).fourthCumulant (fun x => ∑ i ∈ s, f i (x i)) =
      ∑ i ∈ s, (p i).fourthCumulant (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [fourthCumulant, centralMoment]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    simp_rw [add_comm (f i _)]
    rw [fourthCumulant_step p i (fun x => ∑ j ∈ s, f j (x j)) (f i) ?_ ?_ (h i),
      ih, add_comm]
    · intro x y
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i from fun hji => hi (hji ▸ hj))]
    · simp only [expect, mul_sum]
      rw [sum_comm]
      exact sum_eq_zero fun j _ => (expect_pi_eval p j (f j)).trans (h j)

theorem fourthCumulant_pi (p : ∀ i, ProbDist (Y i) R) (f : ∀ i, Y i → R) :
    (pi p).fourthCumulant (fun x => ∑ i, f i (x i)) = ∑ i, (p i).fourthCumulant (f i) := by
  have h := centered_fourthCumulant_pi p (fun i y => f i y - (p i).expect (f i))
    (by intro i; rw [expect_sub, expect_const, sub_self]) univ
  simpa only [sum_sub_distrib, fourthCumulant_shift] using h

theorem centralFourth_pi_le (p : ∀ i, ProbDist (Y i) R) (f : ∀ i, Y i → R) :
    (pi p).centralMoment (fun x => ∑ i, f i (x i)) 4 ≤
      (∑ i, (p i).centralMoment (f i) 4) +
        3 * (pi p).centralMoment (fun x => ∑ i, f i (x i)) 2 ^ 2 := by
  rw [← sub_le_iff_le_add]
  refine (fourthCumulant_pi p f).trans_le ?_
  exact sum_le_sum fun _ _ => sub_le_self _ (by positivity)

end Rati.Learning.ProbDist
