/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Regions covered by at most m closed sets
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {X A : Type*} [TopologicalSpace X] {m : ℕ}

/-- The part of the ambient space covered by at most `m` labels. -/
def region (T : A → Set X) (m : ℕ) : Set X :=
  {p | ∀ s : Finset A, (∀ a ∈ s, p ∈ T a) → s.card ≤ m}

theorem region_open {T : A → Set X} (hf : {a | (T a).Nonempty}.Finite)
    (hc : ∀ a, IsClosed (T a)) (m : ℕ) : IsOpen (region T m) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let J := {a | (T a).Nonempty} \ {a | p ∈ T a}
  have ho : IsOpen (⋂ a ∈ J, (T a)ᶜ) :=
    hf.sdiff.isOpen_biInter fun a _ => (hc a).isOpen_compl
  refine mem_of_superset (ho.mem_nhds (mem_iInter₂.mpr fun _ ha => ha.2)) ?_
  intro q hq s hs
  refine hp s fun a ha => ?_
  by_contra ht
  exact mem_iInter₂.mp hq a ⟨⟨q,hs a ha⟩,ht⟩ (hs a ha)

theorem closed_stages [PerfectlyNormalSpace X] {U : Set X} (hu : IsOpen U) :
    ∃ H : ℕ → Set X, Monotone H ∧ (∀ n, IsClosed (H n)) ∧
      (∀ n, H n ⊆ U) ∧ ∀ p ∈ U, ∃ n, p ∈ H n := by
  obtain ⟨W,ho,he⟩ := hu.isClosed_compl.isGδ.eq_iInter_nat
  have eq : U = ⋃ n, (W n)ᶜ := by rw [← compl_iInter,← he,compl_compl]
  refine ⟨fun n => ⋃ i ∈ Iic n, (W i)ᶜ,?_,fun n =>
    (finite_Iic n).isClosed_biUnion fun i _ => (ho i).isClosed_compl,?_,?_⟩
  · intro n k h p hp
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion₂.mpr ⟨i,le_trans hi h,hp⟩
  · intro n p hp
    obtain ⟨i,_,hp⟩ := mem_iUnion₂.mp hp
    rw [eq]
    exact mem_iUnion.mpr ⟨i,hp⟩
  · intro p hp
    rw [eq] at hp
    obtain ⟨i,hp⟩ := mem_iUnion.mp hp
    exact ⟨i,mem_iUnion₂.mpr ⟨i,mem_Iic.mpr le_rfl,hp⟩⟩

end Rati.Learning.Classification
