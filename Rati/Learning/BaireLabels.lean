/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A countable closed description on an open set

Every nonempty open part contains a nonempty open region of
constant answer. For a countable dense class this is impossible,
since the complement is dense as well.
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Z A : Type*} [TopologicalSpace Z] [BaireSpace Z]

theorem open_part_of_closed_cover {J : Type*} [Countable J] {F : J → Set Z}
    (hc : ∀ i, IsClosed (F i)) {V : Set Z} (ho : IsOpen V) (hv : V.Nonempty)
    (hf : ∀ z ∈ V, ∃ i, z ∈ F i) :
    ∃ (i : J) (W : Set Z), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ W ⊆ F i := by
  let H : Option J → Set Z := fun j => Option.elim j Vᶜ F
  have closed (j : Option J) : IsClosed (H j) := by
    cases j with
    | none => exact ho.isClosed_compl
    | some b => exact hc _
  have full : ⋃ j, H j = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ V
    · obtain ⟨i,hi⟩ := hf z hz
      exact mem_iUnion.mpr ⟨some i,hi⟩
    exact mem_iUnion.mpr ⟨none,hz⟩
  obtain ⟨z,hz,hj⟩ := (dense_iUnion_interior_of_closed closed full).inter_open_nonempty V ho hv
  obtain ⟨j,hj⟩ := mem_iUnion.mp hj
  cases j with
  | none => exact (interior_subset hj hz).elim
  | some i =>
    exact ⟨i,V ∩ interior (F i),ho.inter isOpen_interior,⟨z,hz,hj⟩,
      inter_subset_left,inter_subset_right.trans interior_subset⟩

theorem constant_region {I : Set Z} {g : Z → A}
    (h : (g '' I).Countable ∧ ∀ a, ∃ F : ℕ → Set Z, (∀ i, IsClosed (F i)) ∧
      ∀ z ∈ I, g z = a ↔ ∃ i, z ∈ F i)
    {V : Set Z} (ho : IsOpen V) (hv : V.Nonempty) (hs : V ⊆ I) :
    ∃ W : Set Z, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ ∃ a, ∀ z ∈ W, g z = a := by
  choose F hc hf using h.2
  let : Countable (g '' I) := h.1.to_subtype
  let H (j : (g '' I) × ℕ) := F j.1 j.2
  have cover (z : Z) (hz : z ∈ V) : ∃ j, z ∈ H j := by
    obtain ⟨i,hi⟩ := (hf (g z) z (hs hz)).mp rfl
    exact ⟨(⟨g z,z,hs hz,rfl⟩,i),hi⟩
  obtain ⟨j,W,hw,hn,hu,hf'⟩ :=
    open_part_of_closed_cover (fun j => hc _ _) ho hv cover
  exact ⟨W,hw,hn,hu,j.1,fun z hz => (hf _ z (hs (hu hz))).mpr ⟨j.2,hf' hz⟩⟩

theorem dense_off_countable {S : Set ℝ} (h : S.Countable) : Dense Sᶜ := by
  let : Countable S := h.to_subtype
  have d : Dense (⋂ x : S, ({x.val} : Set ℝ)ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_singleton.isOpen_compl)
      (fun x => dense_compl_singleton x.val)
  apply d.mono
  intro x hx hS
  have hne : x ∈ ({x} : Set ℝ)ᶜ := mem_iInter.mp hx (⟨x,hS⟩ : S)
  exact hne rfl

end Rati.Learning.Classification
