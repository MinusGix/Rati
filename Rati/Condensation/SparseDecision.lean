/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.MixtureEntropy
import Rati.Condensation.ReferenceEntropy

/-!
# Sparse choices under several bounds on expected loss

Keep the input law and each expected loss. Minimize a linear
upper bound on the output entropy. There is at most one extra
row per loss beyond the required one row per input.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E X B J : Type} [Fintype E] [Fintype X] [Finite B] [Fintype J]
    {μ : Law X} {ν : Law E} {x : E → X}

/-- Keep the map to the original space. Any collection of reference
charges can be evaluated on the selected rows. -/
theorem Push.sparse_rows (p : ν.Push μ x) (s : E → B) (d : J → E → ℝ) :
    ∃ (L : Type) (_ : Fintype L) (ρ : Law L) (e : L → E),
      Fintype.card L ≤ Fintype.card X + Fintype.card J ∧ ρ.Push μ (x ∘ e) ∧
      ρ.H (s ∘ e) ≤ ν.H s ∧
      ∀ i, ρ.p.expect (d i ∘ e) = ν.p.expect (d i) := by
  classical
  let := Fintype.ofFinite B
  obtain ⟨a⟩ := μ.nonempty
  let f (w : E) (i : X ⊕ J) := i.elim
    (fun z => if z = a then (1 : ℝ) else if x w = z then 1 else 0)
    (fun j => d j w)
  obtain ⟨L,inst,e,t,c,h,eq,v⟩ :=
    sparsify f (fun w => -log (ν.mass s (s w))) (.inl a)
      (fun _ => by simp [f]) ν.p ν.pos
  let ρ : Law L := ⟨⟨t,fun l => (h l).le,by simpa [f,ν.p.sum_eq_one] using eq (.inl a)⟩,h⟩
  have off (b : X) (hb : b ≠ a) : ρ.mass (x ∘ e) b = μ.p b := by
    rw [← p b]
    simpa [Law.mass,ρ,f,hb,mul_ite] using eq (.inl b)
  have all : ∑ b, (ρ.mass (x ∘ e) b - μ.p b) = 0 := by
    rw [Finset.sum_sub_distrib,ρ.mass_sum,μ.p.sum_eq_one,sub_self]
  rw [Finset.sum_eq_single a (fun i _ hi => sub_eq_zero.mpr (off i hi)) (by simp)] at all
  refine ⟨L,inst,ρ,e,by simpa using c,?_,?_,fun j => eq (.inr j)⟩
  · intro b
    rcases eq_or_ne b a with rfl|ne
    · exact sub_eq_zero.mp all
    exact off b ne
  exact (ρ.reference_entropy (s ∘ e) (ν.mass s) (ν.mass_nonneg s)
    (fun i => ν.mass_pos s (e i)) (ν.mass_sum s).le).1.trans v

theorem Push.sparse_decision (p : ν.Push μ x) (s : E → B) (d : J → X → B → ℝ) :
    ∃ (L : Type) (_ : Fintype L) (ρ : Law L) (y : L → X) (u : L → B),
      Fintype.card L ≤ Fintype.card X + Fintype.card J ∧ ρ.Push μ y ∧
      ρ.H u ≤ ν.H s ∧
      ∀ i, ρ.p.expect (fun a => d i (y a) (u a)) = ν.p.expect (fun a => d i (x a) (s a)) := by
  obtain ⟨L,_,ρ,e,c,r,l,eq⟩ := p.sparse_rows s (fun i a => d i (x a) (s a))
  exact ⟨L,_,ρ,x ∘ e,s ∘ e,c,r,l,eq⟩

end Rati.Condensation.Law
