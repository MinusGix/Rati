/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitRules
import Rati.Condensation.UniformDraw

/-!
# When two draws of the same law can be made to disagree everywhere
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

variable {σ : Law Bool} {Q : ℤ[X]} {D : Type} {n : ℕ}

/-- At a point mass the entire polynomial output law is concentrated
on the label of the corresponding constant word. -/
theorem mass_end [DecidableEq D] (f : (Fin n → Bool) → D) (d : D) (b : Bool) :
    eval (if b then 1 else 0) (massPoly f d) =
      if f (fun _ => b) = d then 1 else 0 := by
  have e : massPoly f d = Flat.event weight (fun w => decide (f w = d)) := by
    simp [massPoly,Flat.event]
  rw [e,event_end]
  simp

/-- Two functions of the very same sample can disagree everywhere
yet have equal distributions. -/
def DisjointDraws (σ : Law Bool) (D : Type) :=
  ∃ (n : ℕ) (f g : (Fin n → Bool) → D), (∀ w, f w ≠ g w) ∧
    ∀ i, (σ.iid n).mass f i = (σ.iid n).mass g i

private theorem endpoint_draw (a : DisjointDraws σ D) (b : Bool) :
    ∃ R : ℤ[X], aeval (σ.p true) R = 0 ∧ eval (if b then 1 else 0) R = 1 := by
  classical
  obtain ⟨m,f,g,u,v⟩ := a
  let i := f (fun _ => b)
  refine ⟨massPoly f i - massPoly g i,?_,?_⟩
  · rw [map_sub,mass_eval,mass_eval,v,sub_self]
  have e : g (fun _ => b) ≠ i := (u _).symm
  rw [eval_sub,mass_end,mass_end]
  simp [e,i]

theorem DisjointDraws.units (a : DisjointDraws σ D)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0) :
    IsUnit (eval 0 Q) ∧ IsUnit (eval 1 Q) := by
  have h (b : Bool) : IsUnit (eval (if b then 1 else 0) Q) := by
    obtain ⟨R,r,v⟩ := endpoint_draw a b
    obtain ⟨g,rfl⟩ := int_dvd i z r
    rw [eval_mul] at v
    exact isUnit_iff_dvd_one.mpr ⟨_,v.symm⟩
  exact ⟨h false,h true⟩

/-- The two endpoint conditions suffice for an everywhere
disagreeing pair, regardless of the derivative test. -/
theorem disjoint_draws_iff (σ : Law Bool) :
    (∃ D : Type, DisjointDraws σ D) ↔
      ∃ Q : ℤ[X], Irreducible Q ∧ aeval (σ.p true) Q = 0 ∧
        IsUnit (eval 0 Q) ∧ IsUnit (eval 1 Q) := by
  constructor
  · rintro ⟨D,a⟩
    obtain ⟨R,r,v⟩ := endpoint_draw a false
    have h : IsAlgebraic ℤ (σ.p true) :=
      ⟨R, fun y => by rw [y,eval_zero] at v; exact zero_ne_one v,r⟩
    obtain ⟨Q,i,z⟩ := irreducible_root h
    exact ⟨Q,i,z,a.units i z⟩
  rintro ⟨Q,_,z,l,r⟩
  obtain ⟨m,f,g,v,h⟩ := selectors l r
  exact ⟨Fin 3,m,f,g,v,h σ z⟩

/-- Two symbols suffice precisely when a fair bit is available. -/
theorem two_draws_iff (σ : Law Bool) :
    DisjointDraws σ (Fin 2) ↔ σ.DrawsUniform 2 := by
  have swap (m : ℕ) (f g : (Fin m → Bool) → Fin 2) (u : ∀ w, f w ≠ g w)
      (i : Fin 2) : (σ.iid m).mass g i = (σ.iid m).mass f (1 - i) := by
    have t : ∀ a b i : Fin 2, a ≠ b → (b = i ↔ a = 1 - i) := by decide
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : g w = i
    · simp [h,(t _ _ _ (u w)).mp h]
    simp [h,mt (t _ _ _ (u w)).mpr h]
  constructor
  · rintro ⟨m,f,g,u,v⟩
    have h := (v 0).trans (swap m f g u 0)
    rw [sub_zero] at h
    have s := (σ.iid m).mass_sum f
    rw [Fin.sum_univ_two] at s
    have a (i : Fin 2) : (σ.iid m).mass f i = (↑(2 : ℕ) : ℝ)⁻¹ := by
      fin_cases i <;> norm_num <;> linarith only [h,s]
    refine ⟨m,?_,f,a⟩
    by_contra! l
    obtain rfl := Nat.eq_zero_of_le_zero l
    let w : Fin 0 → Bool := fun _ => false
    have b : (σ.iid 0).mass f (f w) = 1 := by
      simpa [mass,show ∀ z, f z = f w from fun z => congrArg f (Subsingleton.elim z w)]
        using (σ.iid 0).p.sum_eq_one
    rw [a] at b
    norm_num at b
  rintro ⟨m,_,f,h⟩
  have a : ∀ i : Fin 2, i ≠ 1 - i := by decide
  refine ⟨m,f,fun w => 1 - f w,fun w => a _,fun i => ?_⟩
  rw [swap _ f _ (fun _ => a _), h, h]

/-- Three symbols suffice with no restriction on the original codomain. -/
theorem three_draws_iff (σ : Law Bool) :
    DisjointDraws σ (Fin 3) ↔ ∃ D : Type, DisjointDraws σ D := by
  refine ⟨fun a => ⟨_,a⟩,fun a => ?_⟩
  obtain ⟨Q,_,z,l,r⟩ := (disjoint_draws_iff σ).mp a
  obtain ⟨m,f,g,v,h⟩ := selectors l r
  exact ⟨m,f,g,v,h σ z⟩

end Rati.Condensation.Law.BitPoly
