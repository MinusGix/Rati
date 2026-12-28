/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventDistance

/-!
# Restoring events after reweighting small atoms

The individual small weights may change arbitrarily. The combined
weight of the small outcomes is fixed. Any subset of the new law
can therefore be matched in the old one up to one small atom.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

variable {U : Type} [Fintype U] {μ : Law U} {x δ η : ℝ}

/-- A maximal affordable subset misses the target by less than δ
if all available atoms weigh less than δ. -/
theorem pack (s : Finset U) (d : 0 < δ) (small : ∀ i ∈ s, μ.p i < δ)
    (lo : 0 ≤ x) (hi : x ≤ ∑ i ∈ s, μ.p i) :
    ∃ t ⊆ s, (∑ i ∈ t, μ.p i) ≤ x ∧ x < (∑ i ∈ t, μ.p i) + δ := by
  classical
  let eligible := s.powerset.filter fun t => (∑ i ∈ t, μ.p i) ≤ x
  have empty : ∅ ∈ eligible := by simp [eligible,lo]
  obtain ⟨t,mem,best⟩ := eligible.exists_max_image (fun t => ∑ i ∈ t, μ.p i) ⟨_,empty⟩
  obtain ⟨sub,le⟩ := Finset.mem_filter.mp mem
  have l := Finset.mem_powerset.mp sub
  refine ⟨t,l,le,?_⟩
  by_contra! bad
  have ss : t ⊂ s := ⟨l,fun r => by
    rw [Finset.Subset.antisymm l r] at bad
    linarith only [bad,d,hi]⟩
  obtain ⟨i,inside,out⟩ := Finset.exists_of_ssubset ss
  have ok : insert i t ∈ eligible := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset inside l),?_⟩
    rw [Finset.sum_insert out]
    linarith only [bad,small i inside]
  have k := best _ ok
  rw [Finset.sum_insert out] at k
  linarith only [k,μ.pos i]

/-- Event probabilities of the new weights can be rounded down in
the old law. Only the original weights outside s must be small. -/
theorem restore (s : Finset U) (d : 0 < δ) (small : ∀ i ∉ s, μ.p i < δ)
    {w : U → ℝ} (pos : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (same : ∀ i ∈ s, w i = μ.p i) (t : Finset U) :
    ∃ a, Weak.HasEvent μ a ∧ a ≤ (∑ i ∈ t, w i) ∧ (∑ i ∈ t, w i) < a + δ := by
  classical
  have rest : (∑ i ∈ sᶜ, w i) = ∑ i ∈ sᶜ, μ.p i := by
    have a := Finset.sum_add_sum_compl s w
    rw [total,Finset.sum_congr rfl same] at a
    exact add_left_cancel (a.trans
      ((μ.p.sum_eq_one).symm.trans (Finset.sum_add_sum_compl s μ.p).symm))
  have sub : t \ s ⊆ sᶜ := fun _ i => Finset.mem_compl.mpr (Finset.mem_sdiff.mp i).2
  have le := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)
  obtain ⟨r,rs,l,u⟩ := pack (μ := μ) sᶜ d
    (fun i h => small i (Finset.mem_compl.mp h))
    (Finset.sum_nonneg fun i (_ : i ∈ t \ s) => pos i) (le.trans_eq rest)
  have dis : Disjoint (t ∩ s) r := Finset.disjoint_left.mpr fun _ i j =>
    Finset.mem_compl.mp (rs j) (Finset.mem_inter.mp i).2
  refine ⟨_,event_sum.mpr ⟨(t ∩ s) ∪ r,rfl⟩,?_⟩
  rw [Finset.sum_union dis, ← Finset.sum_inter_add_sum_sdiff t s w,
    Finset.sum_congr rfl (show ∀ i ∈ t ∩ s, w i = μ.p i from
      fun i h => same i (Finset.mem_inter.mp h).2)]
  exact ⟨add_le_add_right l _,by linarith only [u]⟩

theorem transfer (s : Finset U) (d : 0 < δ) (small : ∀ i ∉ s, μ.p i < δ)
    {w : U → ℝ} (pos : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (same : ∀ i ∈ s, w i = μ.p i) (h : near w x η) : near μ.p x (η+δ) := by
  obtain ⟨t,a⟩ := h
  obtain ⟨z,e,l,u⟩ := restore s d small pos total same t
  rw [abs_lt] at a
  exact near_iff.mpr ⟨z,e,abs_lt.mpr ⟨by linarith only [u,a.1],by linarith only [d,l,a.2]⟩⟩

end Rati.Condensation.NoisyParity.Masks.Stability
