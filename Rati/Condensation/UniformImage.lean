/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductEntropy
import Rati.Condensation.WordEntropy
import Rati.Condensation.ReferenceEntropy

/-!
# Uniform finite laws and translations of fibres
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E F G U : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype U]
    {μ : Law E} {ν : Law F} {σ : Law G} {ρ : Law U}

def uniformOn (E : Type) [Fintype E] [Nonempty E] : Law E where
  p := ProbDist.uniform
  pos _ := by rw [ProbDist.uniform_apply]; positivity

def IsUniform (μ : Law E) := ∀ x y, μ.p x = μ.p y

theorem uniformOn_uniform [Nonempty E] : (uniformOn E).IsUniform :=
  fun x y => (ProbDist.uniform_apply x).trans (ProbDist.uniform_apply y).symm

theorem IsUniform.value (u : μ.IsUniform) (x : E) : μ.p x = (Fintype.card E : ℝ)⁻¹ := by
  have m := μ.p.sum_eq_one
  have e : ∑ i, μ.p i = ∑ _ : E, μ.p x := Finset.sum_congr rfl fun i _ => u i x
  rw [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
  exact (eq_inv_of_mul_eq_one_right m)

theorem IsUniform.prod (u : μ.IsUniform) (v : ν.IsUniform) : (μ.prod ν).IsUniform := by
  intro x y
  rw [prod_apply,prod_apply,u x.1 y.1,v x.2 y.2]

theorem IsUniform.iid (u : μ.IsUniform) (n : ℕ) : (μ.iid n).IsUniform :=
  fun x y => Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => u (x i) (y i)

theorem IsUniform.rename (u : μ.IsUniform) (v : ν.IsUniform) (e : E ≃ F) : μ.Push ν e := by
  intro y
  rw [mass,Finset.sum_eq_single (e.symm y)]
  · rw [ite_eq_left (e.apply_symm_apply _),u.value,v.value,Fintype.card_congr e]
  · exact fun i _ h => ite_eq_right (mt e.eq_symm_apply.mpr h)
  simp

theorem IsUniform.translate [AddCommGroup E] [AddCommGroup G] {f : E → G} (u : μ.IsUniform)
    (k : ∀ g : G, ∃ a, ∀ x, f (x + a) = f x + g) (y : G) :
    μ.mass f y = (Fintype.card G : ℝ)⁻¹ := by
  have a (w : G) : μ.mass f w = μ.mass f y := by
    obtain ⟨d,b⟩ := k (y - w)
    unfold mass
    refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun x => ?_
    rw [Equiv.coe_addRight,b,u (x+d) x]
    have e : f x + (y - w) = y ↔ f x = w := by
      rw [← add_sub_assoc,sub_eq_iff_eq_add,add_comm y]
      exact add_right_cancel_iff
    by_cases l : f x = w
    · rw [ite_eq_left l,ite_eq_left (e.mpr l)]
    rw [ite_eq_right l,ite_eq_right (mt e.mp l)]
  have m := μ.mass_sum f
  rw [Finset.sum_congr rfl (fun i _ => a i),Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
  exact eq_inv_of_mul_eq_one_right m

theorem IsUniform.push_add [AddCommGroup E] [AddCommGroup G] {f : E → G} (u : μ.IsUniform)
    (v : σ.IsUniform) (b : ∀ x y, f (x + y) = f x + f y) (h : Function.Surjective f) :
    μ.Push σ f := by
  intro y
  rw [v.value]
  exact u.translate (fun g => by obtain ⟨a,rfl⟩ := h g; exact ⟨a,fun x => b x a⟩) y

end Rati.Condensation.Law
