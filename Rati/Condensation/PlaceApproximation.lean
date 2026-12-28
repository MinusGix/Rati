/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RecoverField
import Rati.Condensation.SeparatingSubring

/-!
# Simultaneous approximation at the visible embeddings

A single repeatable nonconstant event suffices. After that, one
may ask for a different open interval of probabilities at every
visible embedding and realize all of them with a single element.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Set
variable {E : Type} [Fintype E] {σ : Law E}

theorem separate_places {i j : sourceField σ →ₐ[ℚ] ℝ} (v : i ≠ j) :
    ∃ x : sourceField σ, x.val ∈ sourceRing σ ∧ i x ≠ j x := by
  by_contra! h
  let L := i.toRingHom.eqLocusField j.toRingHom
  have t : sourceField σ ≤ L.map (sourceField σ).subtype := by
    apply Subfield.closure_le.mpr
    rintro x ⟨a,b⟩
    let y : sourceField σ := ⟨x,b.mem () a⟩
    exact Subfield.mem_map.mpr ⟨y,h y a,rfl⟩
  apply v
  refine AlgHom.ext fun z => ?_
  obtain ⟨y,l,e⟩ := Subfield.mem_map.mp (t z.property)
  have r : y = z := Subtype.ext e
  subst y
  exact l

theorem place_interpolation {q : sourceField σ} (a : q.val ∈ sourceRing σ)
    (T : Set (sourceField σ →ₐ[ℚ] ℝ)) (p : ∀ i ∈ T, i q ∈ Set.Ioo (0 : ℝ) 1)
    (U : T → Set ℝ) (o : ∀ i, IsOpen (U i)) (n : ∀ i, (U i).Nonempty) :
    ∃ x : sourceField σ, x.val ∈ sourceRing σ ∧ ∀ i : T, i.val x ∈ U i := by
  let _ := minpoly.AlgHom.fintype ℚ (sourceField σ) ℝ
  let B := (sourceRing σ).comap (sourceField σ).subtype
  let f : sourceField σ →+* (T → ℝ) := RingHom.pi (fun i : T => i.val.toRingHom)
  let A := B.map f
  have u : f q ∈ A := Subring.mem_map.mpr ⟨q,a,rfl⟩
  have s (i j : T) (l : i ≠ j) : ∃ g ∈ A, g i ≠ g j := by
    obtain ⟨x,m,h⟩ := separate_places (show i.val ≠ j.val from fun e => l (Subtype.ext e))
    exact ⟨f x,Subring.mem_map.mpr ⟨x,m,rfl⟩,h⟩
  have d := dense_subring u (fun i => p _ i.property) s
  obtain ⟨g,b,h⟩ := d.exists_mem_open
    (isOpen_set_pi (i := Set.univ) Set.finite_univ (s := U) (fun i _ => o i))
    ⟨fun i => (n i).choose,fun i _ => (n i).choose_spec⟩
  obtain ⟨x,m,rfl⟩ := Subring.mem_map.mp b
  exact ⟨x,m,fun i => h i (Set.mem_univ i)⟩

theorem split_interpolation (a : (splitValues σ).Nonempty)
    (U : places σ → Set ℝ) (o : ∀ i, IsOpen (U i)) (n : ∀ i, (U i).Nonempty)
    (s : ∀ i, U i ⊆ Set.Ioo (0 : ℝ) 1) :
    ∃ x : sourceField σ, x.val ∈ splitValues σ ∧ ∀ i : places σ, i.val x ∈ U i := by
  obtain ⟨h,q,b,t⟩ := split_data a
  obtain ⟨x,m,w⟩ := place_interpolation b _ t U o n
  exact ⟨x,(split_iff x).mpr ⟨h,m,fun i u => s ⟨i,u⟩ (w _)⟩,w⟩

/-- The actual probabilities alone recover every visible real
embedding. A spurious embedding can be made negative. -/
theorem places_iff (a : (splitValues σ).Nonempty) (i : sourceField σ →ₐ[ℚ] ℝ) :
    i ∈ places σ ↔ ∀ x : sourceField σ, x.val ∈ splitValues σ → i x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun h x l => ((split_iff x).mp l).2.2 i h,fun h => ?_⟩
  classical
  by_contra c
  obtain ⟨m,q,b,t⟩ := split_data a
  let T := insert i (places σ)
  have p : ∀ j ∈ T, j q ∈ Ioo (0 : ℝ) 1 := Set.forall_mem_insert.mpr
    ⟨h q ((split_iff q).mpr ⟨m,b,t⟩),t⟩
  let U (j : T) := if j.val = i then Iio (0 : ℝ) else Ioo 0 1
  obtain ⟨x,v,y⟩ := place_interpolation b T p U
    (fun j => by unfold U; split <;> [exact isOpen_Iio; exact isOpen_Ioo])
    (fun j => by
      unfold U
      split
      · exact ⟨-1,by norm_num⟩
      exact Set.nonempty_Ioo.mpr zero_lt_one)
  have g : x.val ∈ splitValues σ := by
    refine (split_iff _).mpr ⟨m,v,fun j l => ?_⟩
    have r : j ≠ i := fun e => c (e ▸ l)
    simpa [U,r] using y ⟨j,Set.mem_insert_of_mem _ l⟩
  have e : i x < 0 := by simpa [U] using y ⟨i,Set.mem_insert _ _⟩
  exact e.not_ge (h x g).1.le

end Rati.Condensation.Law.Marginal.Arithmetic
