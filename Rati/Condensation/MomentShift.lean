/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.QuadraticTest

/-!
# Moving many first moments with a low-degree test

A product over disjoint groups shifts every selected coordinate.
Each group consumes two degrees, regardless of its size.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n k m : ℕ} {E : Type} {A B : Finset (Fin n)} {i j : Fin n}
    {g : Fin n → E → ℝ} {u v : (Fin n → E) → ℝ}
    [Fintype E] {p : Fin n → Law E} {a b : ℕ}

structure Shift (p : Fin n → Law E) (g : Fin n → E → ℝ) (A : Finset (Fin n)) (k : ℕ)
    (u : (Fin n → E) → ℝ) : Prop where
  uses : Uses A u
  degree : Degree k u
  nonneg : ∀ x, 0 ≤ u x
  total : (tensor p).p.expect u = 1
  letter : ∀ i ∈ A, ∀ f : E → ℝ, (tensor p).p.expect (fun x => u x * f (x i)) =
    (p i).p.expect f + (p i).p.expect (fun x => g i x * f x)

theorem Shift.empty : Shift p g ∅ 0 (fun _ => 1) :=
  ⟨fun _ _ _ => rfl,.const _,fun _ => zero_le_one,ProbDist.expect_const _ _,
    fun _ e => False.elim (Finset.notMem_empty _ e)⟩

theorem Shift.outside (c : Shift p g A a u) (e : i ∉ A) (f : E → ℝ) :
    (tensor p).p.expect (fun x => u x * f (x i)) = (p i).p.expect f := by
  rw [c.uses.factor p (uses_letter i f) (by simpa using e),c.total,one_mul,expect_letter]

theorem Shift.through (c : Shift p g A a u) (d : Shift p g B b v)
    (l : Disjoint A B) (e : i ∈ A) (f : E → ℝ) :
    (tensor p).p.expect (fun x => u x * v x * f (x i)) =
      (p i).p.expect f + (p i).p.expect (fun x => g i x * f x) := by
  have t : Uses A (fun x => u x * f (x i)) :=
    (c.uses.mul (uses_letter i f)).mono (by simp [e])
  simp only [mul_right_comm (u _) (v _)]
  rw [t.factor p d.uses l,d.total,mul_one,c.letter i e]

theorem Shift.mul (c : Shift p g A a u) (d : Shift p g B b v)
    (l : Disjoint A B) : Shift p g (A ∪ B) (a+b) (fun x => u x * v x) := by
  refine ⟨c.uses.mul d.uses,c.degree.mul d.degree,fun x => mul_nonneg (c.nonneg x)
    (d.nonneg x),?_,?_⟩
  · rw [c.uses.factor p d.uses l,c.total,d.total,mul_one]
  intro i e f
  rcases Finset.mem_union.mp e with k|k
  · exact c.through d l k f
  simp only [mul_comm (u _) (v _)]
  exact d.through c l.symm k f

theorem quadratic_shift (h : ∀ i, (p i).p.expect (g i) = 0)
    (l : ∀ x : Fin n → E, ∑ i ∈ A, g i (x i) ^ 2 ≤ 1) : Shift p g A 2 (quadratic A g) := by
  refine ⟨quadratic_uses,quadratic_degree,fun x => quadratic_nonneg x (l x),?_,?_⟩
  · have c : Uses ∅ (fun _ : Fin n → E => (1 : ℝ)) := fun _ _ _ => rfl
    simpa only [mul_one,ProbDist.expect_const,expect_letter,h,Finset.sum_const_zero,add_zero]
      using quadratic_expect h A c (by simp)
  intro i e f
  rw [quadratic_expect h A (uses_letter i f) (by simp),expect_letter,
    Finset.sum_eq_single_of_mem i e]
  · exact congrArg ((p i).p.expect f + ·) (expect_letter p i (fun x => g i x * f x))
  exact fun j _ t => orthogonal h (uses_letter i f) (by simpa using t)

/-- Cover any requested set by at most a groups of size at most m. -/
theorem exists_shift (h : ∀ i, (p i).p.expect (g i) = 0)
    (l : ∀ B : Finset (Fin n), B.card ≤ m → ∀ x : Fin n → E, ∑ i ∈ B, g i (x i) ^ 2 ≤ 1)
    (e : A.card ≤ a * m) : ∃ u, Shift p g A (a * 2) u := by
  induction a generalizing A with
  | zero =>
    simp only [Nat.zero_mul,nonpos_iff_eq_zero,Finset.card_eq_zero] at e
    subst A
    exact ⟨_,Shift.empty⟩
  | succ a ih =>
    obtain ⟨B,b,y⟩ := Finset.exists_subset_card_eq
      (show min m A.card ≤ A.card from min_le_right _ _)
    rw [Nat.succ_mul] at e ⊢
    obtain ⟨u,c⟩ := ih (A := A \ B) (by rw [Finset.card_sdiff_of_subset b,y]; omega)
    have d := quadratic_shift h (l B (y.trans_le (min_le_left _ _)))
    have w := c.mul d Finset.sdiff_disjoint
    rw [Finset.sdiff_union_of_subset b] at w
    exact ⟨_,w⟩

end Rati.Condensation.Law.Marginal
