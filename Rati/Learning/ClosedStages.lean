/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PointwiseLists
import Rati.Learning.LabelRegion

/-!
# Finite stages of a countable closed cover

At a fixed stage only finitely many closed sets occur. The region
where multiplicity is small enough is open. Exhaust it from within
by closed sets to control overlaps even at missing limit laws.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {A : Type*} {m : ℕ}
variable {Θ E : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}

theorem ClosedLists.stages (h : ClosedLists K f m) :
    ∃ T : ℕ → A → Set (E → ℝ), Monotone T ∧
      (∀ n, {a | (T n a).Nonempty}.Finite) ∧ (∀ n a, IsClosed (T n a)) ∧
      (∀ θ, ∃ n, (K θ).prob ∈ T n (f θ)) ∧
      ∀ n θ, (K θ).prob ∈ region (T n) m := by
  obtain ⟨hr,F,hc,hcover,hov⟩ := h
  let : Countable (range f) := hr.to_subtype
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat (range f)
  let L (n : ℕ) := Subtype.val '' (g ⁻¹' Iic n)
  have hf (n : ℕ) : (L n).Finite :=
    ((finite_Iic n).preimage hg.injOn).image _
  let T (n : ℕ) (a : A) := {_p | a ∈ L n} ∩ ⋃ i ∈ Iic n, F a i
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · intro n k h a p hp
    obtain ⟨i,hi,hp'⟩ := mem_iUnion₂.mp hp.2
    refine ⟨?_,mem_iUnion₂.mpr ⟨i,le_trans hi h,hp'⟩⟩
    obtain ⟨u,hu,he⟩ := hp.1
    exact ⟨u,le_trans hu h,he⟩
  · intro n
    apply (hf n).subset
    rintro _ ⟨p,hp⟩
    exact hp.1
  · intro n a
    have hcl : IsClosed {_p : E → ℝ | a ∈ L n} := by
      by_cases h : a ∈ L n <;> simp [h]
    exact hcl.inter ((finite_Iic n).isClosed_biUnion fun i _ => hc a i)
  · intro θ
    obtain ⟨i,hi⟩ := hcover θ
    let a : range f := ⟨f θ,mem_range_self _⟩
    exact ⟨max i (g a),⟨a,le_max_right i (g a),rfl⟩,
      mem_iUnion₂.mpr ⟨i,mem_Iic.mpr (le_max_left _ _),hi⟩⟩
  · intro n θ s hs
    refine hov θ s fun a ha => ?_
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp (hs a ha).2
    exact ⟨i,hi⟩

end Rati.Learning.Classification
