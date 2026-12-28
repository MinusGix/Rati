/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Information

/-!
# Independent products of finite laws

The index set, observation alphabets and laws can all vary. IID sampling
and simultaneous observations in different environments are instances of
the same construction.
-/

namespace Rati.Learning

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} [∀ i, Fintype (Y i)]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Joint distribution of independent observations with specified marginals. -/
def ProbDist.pi (p : ∀ i, ProbDist (Y i) R) : ProbDist (∀ i, Y i) R where
  prob x := ∏ i, p i (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (p i).nonneg (x i)
  sum_eq_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (p i).sum_eq_one

@[simp]
lemma ProbDist.pi_apply (p : ∀ i, ProbDist (Y i) R) (x : ∀ i, Y i) :
    pi p x = ∏ i, p i (x i) := rfl

theorem ProbDist.expect_pi_prod (p : ∀ i, ProbDist (Y i) R) (g : ∀ i, Y i → R) :
    (pi p).expect (fun x => ∏ i, g i (x i)) = ∏ i, (p i).expect (g i) := by
  simp only [expect, pi_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (x : Y i) => p i x * g i x)).symm

theorem ProbDist.expect_pi_eval (p : ∀ i, ProbDist (Y i) R) (i : ι) (g : Y i → R) :
    (pi p).expect (fun x => g (x i)) = (p i).expect g := by
  let G : ∀ j, Y j → R := Function.update (fun _ _ => 1) i g
  have he (x : ∀ i, Y i) : (∏ j, G j (x j)) = g (x i) := by
    rw [Finset.prod_eq_single i]
    · simp [G]
    · intro j _ hj
      simp [G, Function.update_of_ne hj]
    · simp
  simp_rw [← he]
  rw [expect_pi_prod, Finset.prod_eq_single i]
  · simp [G]
  · intro j _ hj
    simp [G, Function.update_of_ne hj, expect_const]
  · simp

variable {p q : ∀ i, ProbDist (Y i) ℝ}

theorem AbsCont.pi (h : ∀ i, AbsCont (p i) (q i)) :
    AbsCont (ProbDist.pi p) (ProbDist.pi q) := by
  intro x hx
  rw [ProbDist.pi_apply, Finset.prod_ne_zero_iff] at hx ⊢
  exact fun i hi => h i (x i) (hx i hi)

/-- KL divergence adds across independent observations. Support zeros
are allowed as long as the second law covers the first. -/
theorem klDiv_pi (h : ∀ i, AbsCont (p i) (q i)) :
    klDiv (ProbDist.pi p) (ProbDist.pi q) = ∑ i, klDiv (p i) (q i) := by
  have hcoord (i : ι) : klDiv (p i) (q i) =
      ∑ x : ∀ j, Y j, ProbDist.pi p x * Real.log (p i (x i) / q i (x i)) :=
    (ProbDist.expect_pi_eval p i (fun y => Real.log (p i y / q i y))).symm
  simp_rw [hcoord]
  rw [Finset.sum_comm, klDiv]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  by_cases hx : ProbDist.pi p x = 0
  · simp only [hx, zero_mul]
  change ProbDist.pi p x ≠ 0 at hx
  rw [ProbDist.pi_apply, Finset.prod_ne_zero_iff] at hx
  rw [ProbDist.pi_apply, ProbDist.pi_apply, ← Finset.prod_div_distrib,
    Real.log_prod (fun i hi => div_ne_zero (hx i hi) (h i _ (hx i hi)))]

end Rati.Learning
