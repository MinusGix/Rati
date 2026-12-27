/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RootMeanSquare

/-!
# A fourth moment bound for a single finite coordinate
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {P : ProbDist E ℝ}
    {a b C : ℝ} {f g v : E → ℝ}

def spreadFactor (C : ℝ) := 4 + C

theorem spreadFactor_one (c : 0 ≤ C) : 1 ≤ spreadFactor C := by
  unfold spreadFactor
  linarith only [c]

theorem center_mean (p : ProbDist E ℝ) (f : E → ℝ) :
    p.expect (fun x => f x - p.expect f) = 0 := by
  rw [ProbDist.expect_sub,ProbDist.expect_const,sub_self]

theorem split_square (p : ProbDist E ℝ) (f : E → ℝ) :
    p.expect (fun x => f x ^ 2) =
      (p.expect f) ^ 2 + p.expect (fun x => (f x - p.expect f) ^ 2) := by
  have y (x) : (f x - p.expect f)^2 = f x ^ 2 - 2 * p.expect f * f x + (p.expect f)^2 := by ring
  simp only [y,ProbDist.expect_add,ProbDist.expect_sub,ProbDist.expect_const_mul,
    ProbDist.expect_const]
  ring

private theorem fourth_single (p : ProbDist E ℝ) (c : 0 ≤ C)
    (l : ∀ x, 1 ≤ C * p x) (f : E → ℝ) :
    p.expect (fun x => f x ^ 4) ≤ C * (p.expect (fun x => f x ^ 2)) ^ 2 := by
  let m := p.expect (fun x => f x ^ 2)
  have u (x : E) : f x ^ 2 ≤ C * m := by
    have b : p x * f x ^ 2 ≤ m := Finset.single_le_sum
      (f := fun i => p i * f i ^ 2) (fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _))
      (Finset.mem_univ _)
    linarith only [mul_le_mul_of_nonneg_right (l x) (sq_nonneg (f x)),
      mul_le_mul_of_nonneg_left b c]
  have h (x) : f x ^ 4 ≤ C * m * f x ^ 2 :=
    (show f x ^ 4 = f x ^ 2 * f x ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_right (u x) (sq_nonneg _))
  have r := p.expect_mono h
  rw [ProbDist.expect_const_mul,mul_assoc,← sq] at r
  exact r

theorem fourth (p : ProbDist E ℝ) (c : 0 ≤ C) (l : ∀ x, 1 ≤ C * p x) (f : E → ℝ) :
    p.expect (fun x => (f x ^ 2) ^ 2) ≤
      ((p.expect f) ^ 2 + spreadFactor C * p.expect (fun x => (f x - p.expect f)^2))^2 := by
  let a := p.expect f
  let g := fun x => f x - a
  have b : p.expect g = 0 := center_mean _ _
  have u (x : E) : (f x ^ 2) ^ 2 ≤
      a^4 + 4*a^3 * g x + 8*a^2 * g x ^ 2 + 3 * g x ^ 4 := by
    unfold g
    linarith only [sq_nonneg (a * (f x - a) - (f x - a) ^ 2)]
  have j := p.expect_mono u
  simp only [ProbDist.expect_add,ProbDist.expect_const,ProbDist.expect_const_mul,b,mul_zero,
    add_zero] at j
  let m := p.expect (fun x => g x ^ 2)
  have v : 0 ≤ m := expect_nonnegative _ fun _ => sq_nonneg _
  have e : p.expect (fun x => g x ^ 4) ≤ C*m^2 := fourth_single p c l g
  refine j.trans ?_
  change a^4 + 8*a^2 * m + 3 * _ ≤ (a^2 + (4+C)*m)^2
  linarith only [e,mul_nonneg (sq_nonneg a) (mul_nonneg c v),
    sq_nonneg m,mul_nonneg c (sq_nonneg m),sq_nonneg (C*m)]

end Rati.Condensation.Law.Marginal
