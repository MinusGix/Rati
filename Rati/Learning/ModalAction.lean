/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Channel

/-! # Derandomizing finite decisions with nonnegative losses

Choosing a most probable action costs at most the size of
the action space, pointwise in the observation and for every
nonnegative loss. The deterministic replacement is independent
of both the observation law and the loss.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Finset

variable {A Y R : Type*} [Fintype A] [Nonempty A] [Fintype Y]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
theorem exists_modal (p : ProbDist A R) : ∃ a, ∀ b, p b ≤ p a := by
  obtain ⟨a, _, ha⟩ := univ.exists_max_image (fun a => p a) univ_nonempty
  exact ⟨a, fun b => ha b (mem_univ _)⟩

def modalAction (p : ProbDist A R) := (exists_modal p).choose

omit [IsStrictOrderedRing R] in
theorem modalAction_max (p : ProbDist A R) (b : A) : p b ≤ p p.modalAction :=
  (exists_modal p).choose_spec b

theorem modalAction_mass (p : ProbDist A R) : 1 ≤ (Fintype.card A : R) * p p.modalAction := by
  calc
    1 = ∑ a, p a := p.sum_eq_one.symm
    _ ≤ ∑ _ : A, p p.modalAction := sum_le_sum fun a _ => p.modalAction_max a
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem modalAction_loss (p : ProbDist A R) {L : A → R} (h : ∀ a, 0 ≤ L a) :
    L p.modalAction ≤ (Fintype.card A : R) * p.expect L := by
  refine (le_mul_of_one_le_left (h _) p.modalAction_mass).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (fun a _ => mul_nonneg (p.nonneg a) (h a)) (mem_univ _)) (Nat.cast_nonneg _)

theorem modalAction_risk (q : ProbDist Y R) (f : Y → ProbDist A R)
    {L : A → R} (h : ∀ a, 0 ≤ L a) :
    q.expect (fun y => L (f y).modalAction) ≤
      (Fintype.card A : R) * q.expect (fun y => (f y).expect L) := by
  rw [← expect_const_mul]
  exact q.expect_mono fun y => (f y).modalAction_loss h

end Rati.Learning.ProbDist
