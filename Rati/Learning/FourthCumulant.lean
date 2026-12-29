/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Maximal

/-! # Fourth moments under one independent addition

With both summands centered, the fourth moment minus three
times the squared second moment is additive. It suffices
for the old sum to ignore the new coordinate.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Finset

variable {A I R : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def centralMoment (p : ProbDist A R) (f : A → R) (d : ℕ) :=
  p.expect (fun x => (f x - p.expect f) ^ d)

def fourthCumulant (p : ProbDist A R) (f : A → R) :=
  p.centralMoment f 4 - 3 * p.centralMoment f 2 ^ 2

omit [IsStrictOrderedRing R] in
theorem centered_moment {p : ProbDist A R} {f : A → R} (h : p.expect f = 0) (d : ℕ) :
    p.centralMoment f d = p.expect (fun x => f x ^ d) := by
  simp only [centralMoment, h, sub_zero]

theorem fourthCumulant_step (p : ∀ i, ProbDist (Y i) R) (i : I)
    (f : (∀ j, Y j) → R) (g : Y i → R)
    (hf : ∀ x y, f (Function.update x i y) = f x)
    (h₁ : (pi p).expect f = 0) (h₂ : (p i).expect g = 0) :
    (pi p).fourthCumulant (fun x => f x + g (x i)) =
      (pi p).fourthCumulant f + (p i).fourthCumulant g := by
  have h (n : ℕ) (x y) : f (Function.update x i y) ^ n = f x ^ n := by rw [hf]
  have hs : (pi p).expect (fun x => (f x + g (x i)) ^ 2) =
      (pi p).expect (fun x => f x ^ 2) + (p i).expect (fun y => g y ^ 2) := by
    simp_rw [show ∀ a b : R, (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 by
      intros; ring]
    rw [expect_add, expect_add, expect_const_mul, expect_pi_mul_other p i f g hf,
      expect_pi_eval p i (fun y => g y ^ 2), h₂, mul_zero, mul_zero, add_zero]
  have he (a b : R) : (a + b) ^ 4 =
      a ^ 4 + 4 * (a ^ 3 * b) + 6 * (a ^ 2 * b ^ 2) + 4 * (a * b ^ 3) + b ^ 4 := by ring
  have hm : (pi p).expect (fun x => f x + g (x i)) = 0 := by
    rw [expect_add, expect_pi_eval, h₁, h₂, add_zero]
  unfold fourthCumulant
  simp only [centered_moment hm, centered_moment h₁, centered_moment h₂]
  rw [hs]
  simp_rw [he]
  rw [expect_add, expect_add, expect_add, expect_add, expect_const_mul, expect_const_mul,
    expect_const_mul, expect_pi_mul_other p i (fun x => f x ^ 3) g (h 3),
    expect_pi_mul_other p i (fun x => f x ^ 2) (fun y => g y ^ 2) (h 2),
    expect_pi_mul_other p i f (fun y => g y ^ 3) hf, expect_pi_eval p i (fun y => g y ^ 4),
    h₁, h₂]
  ring

end Rati.Learning.ProbDist
