/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IndependentProduct

/-! # Coordinatewise comparison of independent experiments

Resampling one coordinate replaces its marginal. To compare two
product means it therefore suffices to compare the two expectations
of every one-coordinate section. Zero probabilities are allowed.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Finset Function

variable {I R : Type*} [Fintype I] [DecidableEq I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem pi_update (p : ∀ i, ProbDist (Y i) R) (i : I) (q : ProbDist (Y i) R)
    (x : ∀ j, Y j) (y : Y i) :
    pi (update p i q) (update x i y) = q y * ∏ j ∈ univ.erase i, p j (x j) := by
  rw [pi_apply, ← mul_prod_erase _ _ (mem_univ i), update_self, update_self]
  exact congrArg (q y * ·) (prod_congr rfl fun j hj => by
    simp only [update_of_ne (mem_erase.mp hj).1])

theorem expect_pi_update (p : ∀ i, ProbDist (Y i) R) (i : I) (q : ProbDist (Y i) R)
    (f : (∀ j, Y j) → R) :
    (pi (update p i q)).expect f =
    (pi p).expect (fun x => q.expect (fun y => f (update x i y))) := by
  let e : ((∀ j, Y j) × Y i) ≃ ((∀ j, Y j) × Y i) :=
    Function.Involutive.toPerm (fun a => (update a.1 i a.2, a.1 i))
      (by rintro ⟨x, y⟩; simp)
  let F (a : (∀ j, Y j) × Y i) := pi (update p i q) a.1 * f a.1 * p i a.2
  have he := Equiv.sum_comp e F
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  have hv (x : ∀ j, Y j) (y : Y i) :
      F (e (x, y)) = pi p x * (q y * f (update x i y)) := by
    change pi (update p i q) (update x i y) * f (update x i y) * p i (x i) = _
    rw [pi_update, pi_apply, ← mul_prod_erase _ (fun j => p j (x j)) (mem_univ i)]
    ring
  simp_rw [hv, ← mul_sum] at he
  unfold F at he
  simp only [← mul_sum, sum_eq_one, mul_one] at he
  exact he.symm

theorem expect_pi_mono (p q : ∀ i, ProbDist (Y i) R) (f : (∀ j, Y j) → R)
    (h : ∀ i x, (p i).expect (fun y => f (update x i y)) ≤
      (q i).expect (fun y => f (update x i y))) :
    (pi p).expect f ≤ (pi q).expect f := by
  let a (s : Finset I) (i) := if i ∈ s then q i else p i
  have hh (s : Finset I) : (pi p).expect f ≤ (pi (a s)).expect f := by
    induction s using Finset.induction_on with
    | empty => simp [a]
    | @insert i s hi ih =>
      have he : a (insert i s) = update (a s) i (q i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [a]
        simp [a, hj]
      have hp : update (a s) i (p i) = a s := by
        rw [show p i = a s i from by simp [a, hi], update_eq_self]
      have hl := (pi (a s)).expect_mono (h i)
      rw [he, expect_pi_update]
      rw [← expect_pi_update, hp] at hl
      exact ih.trans hl
  simpa [a] using hh univ

end Rati.Learning.ProbDist
