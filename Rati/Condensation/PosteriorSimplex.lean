/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalSlice
import Rati.Condensation.PosteriorBound
import Rati.Condensation.DensityBound

/-!
# Posterior laws as points of the finite simplex

A posterior at a realized signal is the distribution on the
corresponding fibre. This also allows zeros in that distribution.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E F S U : Type} [Fintype E] [Fintype F] (ν : Law F) (z : F → E) (s : F → S)

/-- Condition on any realized message using a finite positive law. -/
theorem slice_at (v : F) :
    ∃ (A : Type) (_ : Fintype A) (ρ : Law A) (e : A → F),
      (∀ a, s (e a) = s v) ∧ ∀ {X : Type} (x : F → X),
        ν.posterior x s (s v) = ρ.mass (x ∘ e) := by
  obtain ⟨K,i,w,B,j,ξ,p,h,l,_⟩ := ν.decompose s
  obtain ⟨a,rfl⟩ := h.surjective v
  exact ⟨_,_,ξ a.1,fun b => p ⟨a.1,b⟩,fun _ => (l _ a).mpr rfl,
    fun {_} x => w.posterior_compound ξ ν x s h l a⟩

theorem posterior_simplex (v : F) : ν.posterior z s (s v) ∈ Seed.weights E := by
  obtain ⟨A,i,ρ,p,_,m⟩ := ν.slice_at s v
  rw [m]
  exact Seed.in_weights _ _

omit [Fintype E] in
theorem posterior_hit (v : F) (x : E) (a : 0 < ν.posterior z s (s v) x) :
    ∃ u, s u = s v ∧ z u = x := by
  obtain ⟨A,i,ρ,p,e,m⟩ := ν.slice_at s v
  rw [m] at a
  obtain ⟨u,b⟩ := (ρ.mass_pos_iff _ _).mp a
  exact ⟨_,e u,b⟩

omit [Fintype E] in
theorem posterior_average (g : (E → ℝ) → ℝ) (K : Type) [Fintype K] (w : Law K)
    {B : K → Type} [∀ k, Fintype (B k)] (ξ : ∀ k, Law (B k))
    {p : (Σ k, B k) → F} (h : (w.compound ξ).Push ν p)
    (l : ∀ a b, s (p a) = s (p b) ↔ a.1 = b.1) :
    ν.p.expect (fun a => g (ν.posterior z s (s a))) =
      w.p.expect (fun k => g ((ξ k).mass (fun b => z (p ⟨k,b⟩)))) := by
  have a (f : F → ℝ) : ν.p.expect f = (w.compound ξ).p.expect (f ∘ p) := (h.expect f).symm
  rw [a,compound_expect]
  simp only [Function.comp_apply,w.posterior_compound ξ ν z s h l]
  exact w.p.expect_congr fun k => (ξ k).p.expect_const (g ((ξ k).mass (fun b => z (p ⟨k,b⟩))))

theorem posterior_entropy (x : E → U) :
    ν.p.expect (fun a => Weighted.entropy (ν.posterior z s (s a)) x) =
      ν.given (x ∘ z) s := by
  obtain ⟨K,i,w,B,j,ξ,p,h,l,d⟩ := ν.decompose s
  rw [ν.posterior_average z s (fun a => Weighted.entropy a x) K w ξ h l,d]
  exact w.p.expect_congr fun k => Weighted.entropy_eq (ρ := ξ k)
    (e := fun b => z (p ⟨k,b⟩)) (fun _ => rfl) x

theorem posterior_score (f : E → ℝ) :
    ν.p.expect (fun a => ∑ x, ν.posterior z s (s a) x * f x) =
      ν.p.expect (f ∘ z) := by
  obtain ⟨K,i,w,B,j,ξ,p,h,l,_⟩ := ν.decompose s
  have a : ν.p.expect (f ∘ z) = (w.compound ξ).p.expect (f ∘ z ∘ p) := (h.expect (f ∘ z)).symm
  rw [ν.posterior_average z s (fun a => ∑ x, a x * f x) K w ξ h l,a,compound_expect]
  exact w.p.expect_congr fun k =>
    (ξ k).group_on (fun b => z (p ⟨k,b⟩)) _ (fun _ => Finset.mem_univ _) f

end Rati.Condensation.Law
