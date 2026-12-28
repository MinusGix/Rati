/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.EventContact

/-!
# A single comparison for all orders over a finite alphabet

Consider two copies of the source weights under arbitrary complex
field automorphisms. An arbitrarily isolated probability admits an
integral comparison supported where its two images agree.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

abbrev Aut := ℂ ≃+* ℂ

/-- The action on real numbers uses the standard inclusion in ℂ. -/
def act (φ : Aut) := φ.toRingHom.comp Complex.ofRealHom

@[simp] theorem act_apply (φ : Aut) (x : ℝ) : act φ x = φ (x : ℂ) := rfl

def along (f : Aut × Aut → Aut) : ℝ →+* (Aut × Aut → ℂ) :=
  RingHom.pi fun i => act (f i)

variable {E : Type} [Fintype E] {σ : Law E}

def joint (σ : Law E) : Subring (Aut × Aut → ℂ) :=
  Subring.closure (Set.range (along Prod.fst ∘ σ.p) ∪ Set.range (along Prod.snd ∘ σ.p))

instance (σ : Law E) : IsNoetherianRing (joint σ) :=
  is_noetherian_subring_closure _ ((Set.finite_range _).union (Set.finite_range _))

private theorem maps_into (f : Aut × Aut → Aut) (e : f = Prod.fst ∨ f = Prod.snd) :
    sourceRing σ ≤ (joint σ).comap (along f) := by
  apply Subring.closure_le.mpr
  rintro _ ⟨a,rfl⟩
  apply Subring.subset_closure
  rcases e with rfl|rfl
  · exact Or.inl ⟨a,rfl⟩
  exact Or.inr ⟨a,rfl⟩

def first (σ : Law E) : sourceRing σ →+* joint σ :=
  ((along Prod.fst).comp (sourceRing σ).subtype).codRestrict (joint σ)
    (fun x => maps_into _ (Or.inl rfl) x.property)

def second (σ : Law E) : sourceRing σ →+* joint σ :=
  ((along Prod.snd).comp (sourceRing σ).subtype).codRestrict (joint σ)
    (fun x => maps_into _ (Or.inr rfl) x.property)

def diagonal (σ : Law E) : joint σ →+* (Aut → ℂ) :=
  RingHom.pi fun i => (Pi.evalRingHom _ (i, i)).comp (joint σ).subtype

/-- The test is integral, even though its values are complex.
One comparison must work for all the specified coordinates. -/
def Compares (σ : Law E) {D : Type} (q : D → ℝ) :=
  ∃ W : joint σ, (∀ i, W.val (i, i) = 1) ∧
    ∀ i j : Aut, W.val (i,j) ≠ 0 → ∀ d, act i (q d) = act j (q d)

theorem Recurring.compare {x : ℝ} (u : Recurring σ x) :
    ∃ W : joint σ, (∀ i, W.val (i, i) = 1) ∧
      ∀ i j : Aut, W.val (i,j) ≠ 0 → act i x = act j x := by
  let q : sourceRing σ := ⟨x,u.mem⟩
  have v (a) : second σ (weight σ a) - first σ (weight σ a) ∈ RingHom.ker (diagonal σ) := by
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    rfl
  obtain ⟨W,l,b⟩ := annihilator (u.contact (q := q) (first σ) (second σ) v)
  rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at l
  refine ⟨W,(fun i => congrFun l.symm i),fun i j h => ?_⟩
  have e : W.val (i,j) * (act j x - act i x) = 0 :=
    congrFun (congrArg Subtype.val b) (i,j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h)).symm

theorem Compares.of_recurring {D : Type} [Finite D] {q : D → ℝ}
    (h : ∀ d, Recurring σ (q d)) : Compares σ q := by
  let _ := Fintype.ofFinite D
  choose W t v using fun d => (h d).compare
  have e (i j) : (∏ d, W d).val (i,j) = ∏ d, (W d).val (i,j) :=
    map_prod ((Pi.evalRingHom _ (i,j)).comp (joint σ).subtype) W _
  refine ⟨∏ d, W d,fun i => by rw [e]; exact prod_eq_one fun _ _ => t _ _,fun i j w d => ?_⟩
  rw [e] at w
  exact v d i j (prod_ne_zero_iff.mp w _ (mem_univ d))

end Rati.Condensation.Law.Marginal.Arithmetic
