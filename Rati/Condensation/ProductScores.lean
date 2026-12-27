/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.QuadraticTest
import Rati.Condensation.ProductMoments

/-!
# Means and mixed second moments of sums of letter scores
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r : ℕ} {E : Type} {f g : Fin n → E → ℝ}

def linearScore (f : Fin n → E → ℝ) (x : Fin n → E) := ∑ i, f i (x i)

theorem linear_degree (f : Fin n → E → ℝ) : Degree 1 (linearScore f) :=
  Degree.sum Finset.univ fun i _ => Degree.letter i (f i)

variable [Fintype E] {p : Fin n → Law E} {q : ProbDist (Fin n → E) ℝ}

theorem linear_mean (p : Fin n → Law E) (f : Fin n → E → ℝ) :
    (tensor p).p.expect (linearScore f) = ∑ i, (p i).p.expect (f i) := by
  unfold linearScore
  rw [expect_partial]
  exact Finset.sum_congr rfl fun i _ => expect_letter _ _ _

theorem linear_pair (h : ∀ i, (p i).p.expect (f i) = 0) (g : Fin n → E → ℝ) :
    (tensor p).p.expect (fun x => linearScore f x * linearScore g x) =
      ∑ i, (p i).p.expect (fun x => f i x * g i x) := by
  simp only [linearScore,Finset.mul_sum,Finset.sum_mul,expect_partial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · exact expect_letter p i (fun x => f i x * g i x)
  · exact fun j _ e => orthogonal h (uses_letter i (g i)) (by simpa using e)
  simp

theorem Agree.linear_zero (a : Agree r q.prob (tensor p).p.prob) (b : 1 ≤ r)
    (h : ∀ i, (p i).p.expect (f i) = 0) : q.expect (linearScore f) = 0 := by
  have l : q.expect (linearScore f) = (tensor p).p.expect (linearScore f) :=
    a.degree ((linear_degree f).mono b)
  simp only [l,linear_mean,h,Finset.sum_const_zero]

theorem Agree.pair (a : Agree r q.prob (tensor p).p.prob) (b : 2 ≤ r)
    (h : ∀ i, (p i).p.expect (f i) = 0) (g : Fin n → E → ℝ) :
    q.expect (fun x => linearScore f x * linearScore g x) =
      ∑ i, (p i).p.expect (fun x => f i x * g i x) :=
  (a.degree (((linear_degree f).mul (linear_degree g)).mono b)).trans (linear_pair h g)

theorem Agree.sq (a : Agree r q.prob (tensor p).p.prob) (b : 2 ≤ r)
    (h : ∀ i, (p i).p.expect (f i) = 0) :
    q.expect (fun x => linearScore f x ^ 2) = ∑ i, (p i).p.expect (fun x => f i x ^ 2) := by
  simp only [_root_.sq]
  exact a.pair b h f

end Rati.Condensation.Law.Marginal
