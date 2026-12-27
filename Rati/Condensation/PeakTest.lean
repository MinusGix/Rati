/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductScores

/-!
# A bounded increasing test for sums near their mean

A single positive value in a centered score suffices. Moving from
zero to the peak gains a fixed multiple of a one-sided exponential
kernel, uniformly over the remaining letters.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {A D a V w y : ℝ}

/-- The positive part of the tangent, discounted by the likelihood. -/
def kernel (w : ℝ) := max (1 + w) 0 * exp (-w)

def probe (A y : ℝ) := -exp (-(max (-1-A) y)/2)

def jump (A D : ℝ) := exp (-D/2) * (1 - exp (-A/2)) / 2

theorem jump_pos (D : ℝ) (h : 0 < A) : 0 < jump A D :=
  div_pos (mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))) zero_lt_two

theorem probe_mono (A : ℝ) : Monotone (probe A) := by
  intro u v h
  exact neg_le_neg (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (max_le_max le_rfl h)) zero_le_two))

theorem probe_sq (A y : ℝ) : (probe A y)^2 ≤ exp ((1+A)/2)^2 := by
  rw [probe,neg_sq]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (by
    linarith only [le_max_left (-1-A) y])) _

theorem kernel_le (w : ℝ) : kernel w ≤ 2 * exp (-w/2) := by
  have e : max (1 + w) 0 ≤ 2 * exp (w/2) := max_le
    (by linarith only [add_one_le_exp (w/2)]) (by positivity)
  refine (mul_le_mul_of_nonneg_right e (exp_pos (-w)).le).trans_eq ?_
  rw [mul_assoc,← exp_add,show w/2 + -w = -w/2 by ring]

theorem probe_jump (p : 0 < A) (e : w ≤ y + A) (d : y ≤ w + D) :
    jump A D * kernel w ≤ probe A (y + A) - probe A y := by
  rcases le_total (1+w) 0 with h|h
  · rw [kernel,max_eq_right h,zero_mul,mul_zero]
    exact sub_nonneg.mpr (probe_mono A (le_add_of_nonneg_right p.le))
  have g : -1-A ≤ y := by linarith only [h,e]
  rw [probe,probe,max_eq_right (g.trans (le_add_of_nonneg_right p.le)),max_eq_right g,
    show -(y+A)/2 = -y/2 + -A/2 by ring,exp_add]
  have t : 0 < 1 - exp (-A/2) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have m : exp (-D/2) * exp (-w/2) ≤ exp (-y/2) := by
    rw [← exp_add,exp_le_exp]
    linarith only [d]
  have j := mul_le_mul_of_nonneg_right m t.le
  refine (mul_le_mul_of_nonneg_left (kernel_le w) (jump_pos D p).le).trans ?_
  unfold jump
  linarith only [j]

variable {E : Type} [Fintype E] {ρ : Law E} {f : E → ℝ}

/-- A prescribed high value and its mass, with a common second moment bound. -/
structure Peak (ρ : Law E) (f : E → ℝ) (A D a V : ℝ) : Prop where
  mean : ρ.p.expect f = 0
  variance : ρ.p.expect (fun x => f x ^ 2) ≤ V
  bounds : ∀ x, f x ∈ Icc (-D) A
  attains : ∃ x, f x = A ∧ a ≤ ρ.p x

theorem Peak.gain (b : Peak ρ f A D a V) (p : 0 < A) (e : w ≤ y + A) (d : y ≤ w + D) :
    (a * A * jump A D) * kernel w ≤ ρ.p.expect (fun x => f x * probe A (y + f x)) := by
  obtain ⟨x,q,h⟩ := b.attains
  have u (j : E) : 0 ≤ f j * (probe A (y + f j) - probe A y) := by
    rcases le_total 0 (f j) with l|l
    · exact mul_nonneg l (sub_nonneg.mpr (probe_mono A (le_add_of_nonneg_right l)))
    exact mul_nonneg_of_nonpos_of_nonpos l
      (sub_nonpos.mpr (probe_mono A (add_le_of_nonpos_right l)))
  have r : ρ.p.expect (fun j => f j * (probe A (y + f j) - probe A y)) =
      ρ.p.expect (fun j => f j * probe A (y + f j)) := by
    simp only [mul_sub,ProbDist.expect_sub,ProbDist.expect_mul_const,b.mean,zero_mul,sub_zero]
  rw [← r]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => ρ.p j * (f j * (probe A (y + f j) - probe A y)))
    (fun j _ => mul_nonneg (ρ.p.nonneg j) (u j)) (Finset.mem_univ x))
  rw [q]
  have k : 0 ≤ kernel w := mul_nonneg (le_max_right _ _) (exp_pos _).le
  calc
    _ ≤ (ρ.p x * A * jump A D) * kernel w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h p.le) (jump_pos D p).le) k
    _ = ρ.p x * (A * (jump A D * kernel w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (probe_jump p e d) p.le) (ρ.p.nonneg _)

end Rati.Condensation.Law.Marginal
