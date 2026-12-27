/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelRevealCosts
import Rati.Condensation.ParityParallelModel

/-!
# Exact realization using three labels on each side
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {U V A B : Type} [Fintype U] [Fintype V] {p q r s t : ℝ}
  {μ : Law U} {ν : Law V} {n : Noise}

variable (u v : U → Bool)

theorem reveal_some (b c : Bool) :
    output (Axis.ofMask μ) (reveal u v) b (some c) =
      if b = c then μ.mass (if b then v else u) true else 0 := by
  rw [output_mask]
  by_cases e : b = c
  · subst c
    rw [ite_eq_left rfl,Law.mass,Law.mass]
    apply Finset.sum_congr rfl
    intro i _
    cases b <;> cases h : u i <;> cases k : v i <;> simp [reveal,h,k]
  rw [ite_eq_right e,Law.mass]
  apply Finset.sum_eq_zero
  intro i _
  simp only [reveal]
  split <;> simp [e]

theorem reveal_none (b : Bool) :
    output (Axis.ofMask μ) (reveal u v) b none =
      1 - μ.mass (if b then v else u) true := by
  have h := sum_output μ (reveal u v) b
  rw [Fintype.sum_option,Fintype.sum_bool,reveal_some,reveal_some] at h
  cases b <;> simpa using (eq_sub_iff_add_eq.mpr h)

theorem charge_reveal (n : Noise) (ν : Law V) :
    charge n (Axis.ofMask μ) (Axis.ofMask ν) (reveal u v) =
      revealPrice n.p (μ.mass u true) (μ.mass v true) := by
  rw [charge_sum,Fintype.sum_option,Fintype.sum_bool]
  simp only [reveal_none,reveal_some,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,revealPrice,
    entry_comm n.p 0 (μ.mass v true)]
  ring

theorem rect_pure (p a c d : ℝ) :
    rect p a 0 c d = 0 ∧ rect p 0 a c d = 0 := by
  simp only [rect,mix,mul_zero,zero_add,add_zero,zero_mul,sub_zero]
  rw [show c*((1-p)*a) = a*((1-p)*c) by ring,show d*(p*a) = a*(p*d) by ring,
    show c*(p*a) = a*(p*c) by ring,show d*((1-p)*a) = a*((1-p)*d) by ring]
  simp [scale_pair]

theorem reveal_sum (n : Noise) (μ : Law U) (c d : ℝ) :
    (∑ z, rect n.p (output (Axis.ofMask μ) (reveal u v) false z)
      (output (Axis.ofMask μ) (reveal u v) true z) c d) =
      rect n.p (1 - μ.mass u true) (1 - μ.mass v true) c d := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [reveal_none,reveal_some,(rect_pure n.p _ c d).1,(rect_pure n.p _ c d).2]

theorem realize_reveals (n : Noise) (μ : Law U) (ν : Law V) (k l : V → Bool) :
    tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send (reveal u v) (reveal k l)) =
      revealCosts n (μ.mass u true) (μ.mass v true) (ν.mass k true) (ν.mass l true) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [first_cost]
    exact charge_reveal k l n μ
  · rw [second_cost]
    exact charge_reveal u v n ν
  rw [joint_sum,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [term,← output.eq_def,reveal_sum]
  conv_lhs => arg 2; ext; rw [rect_swap]
  rw [reveal_sum,rect_swap]
  rfl

theorem reveals (n : Noise) (a : CanReveal μ q r) (b : CanReveal ν s t) :
    revealCosts n q r s t ∈ available n μ ν := by
  obtain ⟨⟨f,rfl⟩,⟨g,rfl⟩,_⟩ := a
  obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩,_⟩ := b
  rw [← realize_reveals]
  exact sent n μ ν _ _

end Rati.Condensation.NoisyParity.Masks.Parallel
