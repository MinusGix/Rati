/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DrawCriterion

/-!
# Test the integer weights by a finite gcd

For reduced weights take the gcd of products of two distinct
weights. It equals one exactly when every prime leaves two
available letters.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Function Allocation
variable {E D : Type} [Fintype E] [Fintype D] {μ : Law E} {W : E → ℕ} {N n : ℕ}

section
variable [DecidableEq E]

def pairGcd (W : E → ℕ) := Finset.univ.gcd (pairWeight W)

theorem pairGcd_iff : pairGcd W = 1 ↔ TwoWeights W := by
  constructor
  · intro h p r
    by_contra z
    push Not at z
    have a : p ∣ pairGcd W := by
      apply Finset.dvd_gcd
      intro i _
      rcases i with ⟨⟨x,y⟩,o⟩
      by_cases b : p ∣ W x
      · exact dvd_mul_of_dvd_left b _
      exact dvd_mul_of_dvd_right (z x y o b) _
    rw [h] at a
    exact r.ne_one (Nat.eq_one_of_dvd_one a)
  intro h
  by_contra c
  obtain ⟨p,r,l⟩ := Nat.exists_prime_and_dvd c
  obtain ⟨i,u⟩ := primitive_pairs W h p r
  exact u (l.trans (Finset.gcd_dvd (Finset.mem_univ i)))

/-- Allowed row denominators divide a power of this number. -/
def rowBase (N : ℕ) (W : E → ℕ) := if pairGcd W = 1 then N else 1

theorem rowBase_pos (W : E → ℕ) (l : 0 < N) : 0 < rowBase N W := by
  unfold rowBase
  split <;> omega

theorem draw_base (h : ∀ i, (W i : ℝ) = N * μ.p i) (l : 0 < N) :
    μ.DrawsUniform (rowBase N W) := by
  unfold rowBase
  split
  · rename_i e
    exact draws_uniform h l (pairGcd_iff.mp e)
  refine ⟨1,zero_lt_one,fun _ => 0,fun i => ?_⟩
  rw [mass]
  simp [(μ.iid 1).p.sum_eq_one,Subsingleton.elim (0 : Fin 1) i]

end

end Rati.Condensation.Law
