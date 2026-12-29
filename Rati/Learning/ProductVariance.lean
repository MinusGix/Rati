/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductFourth

/-! # Variance and fourth moment budgets for independent sums

A variance budget H and fourth cumulant budget K for each
term give a fourth moment bound by the sum of K plus three
times the square of the sum of H.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Finset

variable {A I R : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem centralSecond_pi (p : ∀ i, ProbDist (Y i) R) (f : ∀ i, Y i → R) :
    (pi p).centralMoment (fun x => ∑ i, f i (x i)) 2 =
      ∑ i, (p i).centralMoment (f i) 2 := by
  have h := expect_pi_sum_sq p (fun i y => f i y - (p i).expect (f i))
    (by intro i; rw [expect_sub, expect_const, sub_self])
  have hm : (pi p).expect (fun x => ∑ i, f i (x i)) = ∑ i, (p i).expect (f i) := by
    rw [expect_sum (pi p) (fun i x => f i (x i))]
    exact sum_congr rfl fun i _ => expect_pi_eval p i (f i)
  simpa only [centralMoment, hm, sum_sub_distrib] using h

theorem second_nonneg (p : ProbDist A R) (f : A → R) : 0 ≤ p.centralMoment f 2 :=
  sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg _)

theorem centralFourth_budget (p : ∀ i, ProbDist (Y i) R) (f : ∀ i, Y i → R)
    {H K : I → R} (h : ∀ i, (p i).centralMoment (f i) 2 ≤ H i)
    (hk : ∀ i, (p i).fourthCumulant (f i) ≤ K i) :
    (pi p).centralMoment (fun x => ∑ i, f i (x i)) 4 ≤
      (∑ i, K i) + 3 * (∑ i, H i) ^ 2 := by
  have hs := fourthCumulant_pi p f
  rw [fourthCumulant, centralSecond_pi] at hs
  rw [← sub_le_iff_le_add]
  refine le_trans ?_ (hs.trans_le (sum_le_sum fun i _ => hk i))
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => second_nonneg _ _) (sum_le_sum fun i _ => h i) 2)
    (by norm_num))

end Rati.Learning.ProbDist
