/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitMonomials
import Rati.Condensation.TupleMoments

/-!
# A reproducing kernel for the small subsets of a word

At a fixed word x, normalize each indicator of agreement by its
one-letter probability and subtract one. Products on distinct sets
are orthogonal. Their sum has squared norm equal to its value at x.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset
namespace WordKernel

variable {D : Type} [Fintype D] {n t : ℕ} (κ : Law D)

open Classical in
def score (a b : D) : ℝ := (if b = a then (κ.p a)⁻¹ else 0) - 1

def weight (a : D) := (κ.p a)⁻¹ - 1

theorem weight_nonneg (a : D) : 0 ≤ weight κ a :=
  sub_nonneg.mpr ((one_le_inv₀ (κ.pos a)).mpr (κ.p.le_one a))

theorem score_center (a : D) : κ.p.expect (score κ a) = 0 := by
  classical
  simp [score, ProbDist.expect, mul_ite,
    κ.p.sum_eq_one,(κ.pos _).ne',mul_sub,sum_sub_distrib]

theorem score_square (a : D) :
    κ.p.expect (fun b => score κ a b * score κ a b) = weight κ a := by
  classical
  have e (b) : score κ a b * score κ a b =
      (if b = a then (κ.p a)⁻¹ * weight κ a else 0) - score κ a b := by
    by_cases l : b = a
    · subst b
      simp [score,weight]
      ring
    simp [l,score]
  simp_rw [e]
  rw [ProbDist.expect_sub,score_center,sub_zero]
  simp [ProbDist.expect,mul_ite,← mul_assoc,(κ.pos _).ne']

def factor (a : D) (s : Finset (Fin n)) (i : Fin n) (b : D) :=
  if i ∈ s then score κ a b else 1

def basis (x : Fin n → D) (s : Finset (Fin n)) (y : Fin n → D) :=
  ∏ i, factor κ (x i) s i (y i)

theorem basis_eq (x : Fin n → D) (s : Finset (Fin n)) (y : Fin n → D) :
    basis κ x s y = ∏ i ∈ s, score κ (x i) (y i) :=
  Fintype.prod_ite_mem s (fun i => score κ (x i) (y i))

theorem self (x : Fin n → D) (s : Finset (Fin n)) :
    basis κ x s x = ∏ i ∈ s, weight κ (x i) := by
  simp [basis_eq,score,weight]

theorem uses (x : Fin n → D) (s : Finset (Fin n)) : Uses s (basis κ x s) := by
  intro y z h
  rw [basis_eq,basis_eq]
  exact prod_congr rfl fun i a => by rw [h i a]

theorem orthogonal (x : Fin n → D) (s u : Finset (Fin n)) :
    (κ.iid n).p.expect (fun y => basis κ x s y * basis κ x u y) =
      if s = u then basis κ x s x else 0 := by
  let f (i) (b) := factor κ (x i) s i b * factor κ (x i) u i b
  have a : (κ.iid n).p.expect (fun y => basis κ x s y * basis κ x u y) =
      ∏ i, κ.p.expect (f i) := by
    simp only [basis,← prod_mul_distrib]
    exact κ.iid_factor n f
  rw [a]
  split
  · next h =>
      subst u
      rw [basis]
      refine prod_congr rfl fun i _ => ?_
      by_cases e : i ∈ s
      · simpa [f,factor,e,score,weight] using score_square κ (x i)
      simp [f,factor,e]
  next h =>
    obtain ⟨i,e⟩ := not_forall.mp (mt Finset.ext h)
    apply prod_eq_zero (Finset.mem_univ i)
    by_cases k : i ∈ s
    · have b : i ∉ u := fun g => e (iff_of_true k g)
      simpa [f,factor,k,b] using score_center κ (x i)
    have b : i ∈ u := by by_contra g; exact e (iff_of_false k g)
    simpa [f,factor,k,b] using score_center κ (x i)

def kernel (x : Fin n → D) (t : ℕ) (y : Fin n → D) :=
  ∑ s ∈ SignedFilter.small n t, basis κ x s y

def volume (x : Fin n → D) (t : ℕ) :=
  ∑ s ∈ SignedFilter.small n t, ∏ i ∈ s, weight κ (x i)

theorem diagonal (x : Fin n → D) (t : ℕ) : kernel κ x t x = volume κ x t := by
  simp only [kernel,volume,self]

theorem kernel_degree (x : Fin n → D) (t : ℕ) : Degree t (kernel κ x t) :=
  .sum _ fun s a => .term (mem_filter.mp a).2 (uses κ x s)

theorem kernel_square (x : Fin n → D) (t : ℕ) :
    (κ.iid n).p.expect (fun y => kernel κ x t y ^ 2) = volume κ x t := by
  have swap {I : Type} (s : Finset I) (f : I → (Fin n → D) → ℝ) :
      (κ.iid n).p.expect (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, (κ.iid n).p.expect (f i) := by
    simp only [ProbDist.expect,mul_sum]
    rw [Finset.sum_comm]
  let S := SignedFilter.small n t
  simp only [kernel,sq,sum_mul]
  simp only [mul_sum]
  rw [swap S (fun i w => ∑ j ∈ S, basis κ x i w * basis κ x j w)]
  refine sum_congr rfl fun i a => ?_
  rw [swap S (fun j w => basis κ x i w * basis κ x j w)]
  simp only [orthogonal,sum_ite_eq,self,show i ∈ S from a,↓reduceIte]

end WordKernel

end Rati.Condensation.Law.Marginal
