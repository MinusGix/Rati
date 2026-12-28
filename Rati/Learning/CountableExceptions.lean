/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ContinuousStatistic

/-!
# An arbitrary classifier with countably many exceptions

One list slot is reserved for the ordinary answer. The exceptional
values can be covered by singletons. This gives a pointwise limit
of at least one half even for infinitely many different exceptions.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E Z A : Type*} [Fintype E] [TopologicalSpace Z] [T1Space Z]
    {K : Channel Θ E ℝ} {t : Θ → Z} {g : Z → A} {a : A}

theorem Statistic.countable_exceptions (T : Statistic K t) (θ : Θ)
    (hc : {z | z ∈ range t ∧ g z ≠ a}.Countable) : Beats K (g ∘ t) 2 := by
  classical
  let S := {z | z ∈ range t ∧ g z ≠ a}
  have hf : (g '' range t).Countable := by
    apply ((hc.image g).insert a).mono
    rintro _ ⟨z,hz,rfl⟩
    by_cases h : g z = a
    · exact .inl h
    exact .inr ⟨z,⟨hz,h⟩,rfl⟩
  have hx : ∀ b : A, IsGδ (S ∩ g ⁻¹' {b})ᶜ :=
    fun _ => (hc.mono inter_subset_left).isGδ_compl
  choose U ho he using fun b => (hx b).eq_iInter_nat
  let F (b : A) (n : ℕ) := if b = a then univ else (U b n)ᶜ
  have hm (b : A) (z : Z) : (∃ n, z ∈ F b n) ↔ b = a ∨ z ∈ S ∧ g z = b := by
    by_cases h : b = a
    · simp [F,h]
    simp only [F,ite_eq_right h,← mem_iUnion,← compl_iInter,← he,compl_compl,
      mem_inter_iff,mem_preimage,mem_singleton_iff,h,false_or]
  refine (T.pointwise_iff θ g (by decide : 0 < 2)).mpr ⟨hf,F,?_,?_,?_⟩
  · intro b n
    unfold F
    split
    · exact isClosed_univ
    exact (ho b n).isClosed_compl
  · intro z hz
    by_cases h : g z = a
    · exact (hm _ _).mpr (.inl h)
    exact (hm _ _).mpr (.inr ⟨⟨hz,h⟩,rfl⟩)
  intro z _ s hs
  have sub : s ⊆ ({a,g z} : Finset A) := by
    intro b hb
    rcases (hm b z).mp (hs b hb) with ha | ⟨_,ha⟩ <;> simp [ha]
  exact (Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (by simp))

end Rati.Learning.Classification
