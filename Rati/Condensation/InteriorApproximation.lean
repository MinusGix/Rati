/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.InteriorValues
import Rati.Condensation.SeparatingSubring

/-!
# Recover the visible real embeddings by approximation

A subring generating a number field separates its embeddings.
A single point inside the open unit interval at every requested
embedding yields simultaneous approximation.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Set
variable {K : Subfield ℝ} {A : Subring ℝ}

theorem Generates.separate (g : Generates A K) {i j : K →ₐ[ℚ] ℝ} (v : i ≠ j) :
    ∃ x : K, x.val ∈ A ∧ i x ≠ j x := by
  by_contra! h
  let L := i.toRingHom.eqLocusField j.toRingHom
  have t : K ≤ L.map K.subtype := by
    apply g.trans
    apply Subfield.closure_le.mpr
    intro x m
    let y : K := ⟨x,m.2⟩
    exact Subfield.mem_map.mpr ⟨y,h y m.1,rfl⟩
  apply v
  refine AlgHom.ext fun z => ?_
  obtain ⟨y,l,e⟩ := Subfield.mem_map.mp (t z.property)
  have r : y = z := Subtype.ext e
  subst y
  exact l

theorem Generates.interpolate [FiniteDimensional ℚ K] (g : Generates A K)
    {q : K} (a : q.val ∈ A)
    (T : Set (K →ₐ[ℚ] ℝ)) (p : ∀ i ∈ T, i q ∈ Set.Ioo (0 : ℝ) 1)
    (U : T → Set ℝ) (o : ∀ i, IsOpen (U i)) (n : ∀ i, (U i).Nonempty) :
    ∃ x : K, x.val ∈ A ∧ ∀ i : T, i.val x ∈ U i := by
  let _ := minpoly.AlgHom.fintype ℚ K ℝ
  let B := A.comap K.subtype
  let f : K →+* (T → ℝ) := RingHom.pi (fun i : T => i.val.toRingHom)
  let C := B.map f
  have u : f q ∈ C := Subring.mem_map.mpr ⟨q,a,rfl⟩
  have s (i j : T) (l : i ≠ j) : ∃ g ∈ C, g i ≠ g j := by
    obtain ⟨x,m,h⟩ := g.separate (show i.val ≠ j.val from fun e => l (Subtype.ext e))
    exact ⟨f x,Subring.mem_map.mpr ⟨x,m,rfl⟩,h⟩
  have d := dense_subring u (fun i => p _ i.property) s
  obtain ⟨g,b,h⟩ := d.exists_mem_open
    (isOpen_set_pi (i := Set.univ) Set.finite_univ (s := U) (fun i _ => o i))
    ⟨fun i => (n i).choose,fun i _ => (n i).choose_spec⟩
  obtain ⟨x,m,rfl⟩ := Subring.mem_map.mp b
  exact ⟨x,m,fun i => h i (Set.mem_univ i)⟩

/-- The interval test recovers the embeddings used to define it. -/
theorem Generates.visible_iff [FiniteDimensional ℚ K] (g : Generates A K)
    {V : Set (K →ₐ[ℚ] ℝ)} (a : (interiorValues A K V).Nonempty) (i : K →ₐ[ℚ] ℝ) :
    i ∈ V ↔ ∀ x : K, x.val ∈ interiorValues A K V → i x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun h x l => ((interior_iff x).mp l).2 i h,fun h => ?_⟩
  classical
  by_contra c
  obtain ⟨z,b,d,t⟩ := a
  let q : K := ⟨z,d⟩
  let T := insert i V
  have p : ∀ j ∈ T, j q ∈ Ioo (0 : ℝ) 1 := Set.forall_mem_insert.mpr
    ⟨h q ((interior_iff q).mpr ⟨b,t⟩),t⟩
  let U (j : T) := if j.val = i then Iio (0 : ℝ) else Ioo 0 1
  obtain ⟨x,v,y⟩ := g.interpolate (q := q) b T p U
    (fun j => by unfold U; split <;> [exact isOpen_Iio; exact isOpen_Ioo])
    (fun j => by
      unfold U
      split
      · exact ⟨-1,by norm_num⟩
      exact Set.nonempty_Ioo.mpr zero_lt_one)
  have g : x.val ∈ interiorValues A K V := by
    refine (interior_iff _).mpr ⟨v,fun j l => ?_⟩
    have r : j ≠ i := fun e => c (e ▸ l)
    simpa [U,r] using y ⟨j,Set.mem_insert_of_mem _ l⟩
  have e : i x < 0 := by simpa [U] using y ⟨i,Set.mem_insert _ _⟩
  exact e.not_ge (h x g).1.le

end Rati.Condensation.Law.Marginal.Arithmetic
