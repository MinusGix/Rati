/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentAlgebra

/-!
# A nonnegative test with a prescribed linear term

Use the off-diagonal part of a square. Its expectation against
any one-letter score is zero, while subtracting the diagonal
costs at most one if the letters are bounded and scaled.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n k m : ℕ} {E : Type} {A B : Finset (Fin n)} {i j : Fin n}
    {g : Fin n → E → ℝ} {u v : (Fin n → E) → ℝ}

def quadratic (A : Finset (Fin n)) (g : Fin n → E → ℝ) (x : Fin n → E) :=
  1 + (∑ i ∈ A, g i (x i)) +
    (1/2 : ℝ) * ∑ i ∈ A, ∑ j ∈ A.erase i, g i (x i) * g j (x j)

theorem quadratic_degree : Degree 2 (quadratic A g) :=
  ((Degree.const 1).add
    ((Degree.sum A fun i _ => Degree.letter i (g i)).mono (show 1 ≤ 2 by decide))).add
    ((Degree.sum A fun i _ => Degree.sum (A.erase i) fun j _ =>
      (Degree.letter i (g i)).mul (Degree.letter j (g j))).scale (1/2))

theorem quadratic_uses : Uses A (quadratic A g) := by
  intro x y e
  have m (i) (h : i ∈ A) : g i (x i) = g i (y i) := by rw [e i h]
  rw [quadratic,quadratic,Finset.sum_congr rfl m]
  congr 2
  refine Finset.sum_congr rfl fun i l => Finset.sum_congr rfl fun j k => ?_
  rw [m i l,m j (Finset.mem_of_mem_erase k)]

theorem quadratic_nonneg (x : Fin n → E) (b : ∑ i ∈ A, g i (x i) ^ 2 ≤ 1) :
    0 ≤ quadratic A g x := by
  have e : ∑ i ∈ A, ∑ j ∈ A.erase i, g i (x i) * g j (x j) =
      (∑ i ∈ A, g i (x i)) ^ 2 - ∑ i ∈ A, g i (x i) ^ 2 := by
    rw [sq,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i m => ?_
    rw [Finset.mul_sum,sq,Finset.sum_erase_eq_sub m]
  rw [quadratic,e]
  linarith only [b,sq_nonneg (1 + ∑ i ∈ A, g i (x i))]

variable [Fintype E] {p : Fin n → Law E}

theorem orthogonal (h : ∀ i, (p i).p.expect (g i) = 0) (l : Uses B v) (e : i ∉ B) :
    (tensor p).p.expect (fun x => g i (x i) * v x) = 0 := by
  rw [(uses_letter i (g i)).factor p l (by simpa using e),expect_letter,h,zero_mul]

theorem pair_orthogonal (h : ∀ i, (p i).p.expect (g i) = 0)
    (l : Uses B v) (b : B.card ≤ 1) (e : j ≠ i) :
    (tensor p).p.expect (fun x => g i (x i) * g j (x j) * v x) = 0 := by
  by_cases t : i ∈ B
  · have u : j ∉ B := fun a => e (Finset.card_le_one.mp b j a i t)
    simp only [mul_assoc,mul_left_comm (g i _) (g j _)]
    exact orthogonal h ((uses_letter i (g i)).mul l) (by simp [e,u])
  simp only [mul_assoc]
  exact orthogonal h ((uses_letter j (g j)).mul l) (by simp [Ne.symm e,t])

theorem expect_partial {I : Type} (P : Law E) (A : Finset I) (f : I → E → ℝ) :
    P.p.expect (fun x => ∑ i ∈ A, f i x) = ∑ i ∈ A, P.p.expect (f i) := by
  simp only [ProbDist.expect,Finset.mul_sum]
  exact Finset.sum_comm

theorem quadratic_expect (h : ∀ i, (p i).p.expect (g i) = 0) (A : Finset (Fin n))
    (l : Uses B v) (b : B.card ≤ 1) :
    (tensor p).p.expect (fun x => quadratic A g x * v x) =
      (tensor p).p.expect v + ∑ i ∈ A, (tensor p).p.expect (fun x => g i (x i) * v x) := by
  simp only [quadratic,add_mul,one_mul,mul_assoc (1/2 : ℝ),Finset.sum_mul,
    ProbDist.expect_add,ProbDist.expect_const_mul,expect_partial]
  refine add_eq_left.mpr (mul_eq_zero_of_right _ ?_)
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j e =>
    pair_orthogonal h l b (Finset.mem_erase.mp e).1

end Rati.Condensation.Law.Marginal
