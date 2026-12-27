/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitCollision
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Coincidence modulo a maximal ideal of the joint ring
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {A K : Type} [CommRing A] [Field K]

/-- The joint ring obtained by adjoining y to the image of f. -/
def jointRing (f : A →+* K) (y : K) := (eval₂RingHom f y).range

/-- The difference considered in the joint ring. -/
def jointDiff (f : A →+* K) (x : A) (y : K) : jointRing f y :=
  ⟨f x - y, C x - X,by simp [coe_eval₂RingHom]⟩

theorem collision_iff_nonunit (f : A →+* K) (x : A) (y : K) :
    Collision f x y ↔ ¬IsUnit (jointDiff f x y) := by
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨U,h⟩
    refine IsUnit.of_mul_eq_one ((eval₂RingHom f y).rangeRestrict U) (Subtype.ext ?_)
    change (f x - y) * eval₂ f y U = 1
    rwa [eval₂_eq_eval_map]
  intro h
  obtain ⟨b,t⟩ := h.exists_right_inv
  obtain ⟨U,e⟩ := b.property
  refine ⟨U,?_⟩
  rw [eval_map, ← coe_eval₂RingHom,e]
  exact congrArg Subtype.val t

theorem collision_iff_maximal (f : A →+* K) (x : A) (y : K) :
    Collision f x y ↔ ∃ I : Ideal (jointRing f y), I.IsMaximal ∧ jointDiff f x y ∈ I := by
  rw [collision_iff_nonunit, ← Ideal.span_singleton_eq_top]
  constructor
  · intro l
    obtain ⟨I,m,c⟩ := Ideal.exists_le_maximal _ l
    exact ⟨I,m,c (Ideal.subset_span (Set.mem_singleton _))⟩
  rintro ⟨I,m,c⟩ h
  apply m.ne_top
  apply top_unique
  rw [← h,Ideal.span_le]
  exact Set.singleton_subset_iff.mpr c

end Rati.Condensation.Law.BitPoly
