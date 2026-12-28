/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMaskWindow

/-!
# Testing interval coverage by sorting the atoms

The worst shortfall comes from a gap before one atom. To test a
window it suffices to compare each mass with the total of all
strictly smaller masses. Equal weights pose no problem.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

variable {U : Type} [Fintype U] {μ : Law U} {δ t x : ℝ}

/-- Total mass in strictly smaller atoms. -/
def smaller (μ : Law U) (i : U) :=
  ∑ j ∈ Finset.univ.filter (fun j => μ.p j < μ.p i), μ.p j

theorem Window.gaps (h : Window μ t δ) (d : 0 ≤ δ) (i : U) :
    min t (μ.p i) ≤ smaller μ i + δ := by
  by_contra! lt
  obtain ⟨x,l,u⟩ := exists_between lt
  have a : 0 ≤ smaller μ i := Finset.sum_nonneg fun j _ => μ.p.nonneg j
  obtain ⟨y,hy,e,b⟩ := h x ⟨(add_nonneg a d).trans l.le,(lt_min_iff.mp u).1.le⟩
  obtain ⟨s,rfl⟩ := event_sum.mp e
  have sub : s ⊆ Finset.univ.filter (fun j => μ.p j < μ.p i) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.single_le_sum (fun w _ => μ.p.nonneg w) hj).trans_lt
        (hy.2.trans_lt (lt_min_iff.mp u).2)⟩
  have le : (∑ j ∈ s, μ.p j) ≤ smaller μ i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => μ.p.nonneg j)
  linarith only [le,b,l]

/-- Greedy descending selection. When the next atom is too large
and all the smaller ones still fall short, that gap costs at most δ. -/
private theorem greedy (d : 0 ≤ δ) (gap : ∀ i, min t (μ.p i) ≤ smaller μ i + δ)
    (s : Finset U) (closed : ∀ i ∈ s, ∀ j, μ.p j < μ.p i → j ∈ s)
    (hx : x ∈ Icc 0 t) (room : x ≤ ∑ i ∈ s, μ.p i) :
    ∃ a ⊆ s, (∑ i ∈ a, μ.p i) ≤ x ∧ x - (∑ i ∈ a, μ.p i) ≤ δ := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      simp only [Finset.sum_empty] at room
      exact ⟨∅,Finset.Subset.rfl,by simpa using hx.1,by simpa using room.trans d⟩
    obtain ⟨i,hi,top⟩ := Finset.exists_max_image s μ.p ne
    have sub {j} (hj : μ.p j < μ.p i) : j ∈ s.erase i :=
      Finset.mem_erase.mpr ⟨fun eq => hj.ne (congrArg μ.p eq),closed i hi j hj⟩
    have go := @ih (s.erase i) (Finset.erase_ssubset hi)
    have c : ∀ j ∈ s.erase i, ∀ k, μ.p k < μ.p j → k ∈ s.erase i :=
      fun j hj _ k => sub (k.trans_le (top j (Finset.mem_of_mem_erase hj)))
    rcases le_or_gt (μ.p i) x with pay|skip
    · rw [← Finset.sum_erase_add s _ hi] at room
      obtain ⟨a,ha,l,u⟩ := go (x := x-μ.p i) c
        ⟨sub_nonneg.mpr pay,(sub_le_self _ (μ.p.nonneg _)).trans hx.2⟩
        (sub_le_iff_le_add.mpr room)
      refine ⟨insert i a,Finset.insert_subset hi (ha.trans (Finset.erase_subset _ _)),?_⟩
      rw [Finset.sum_insert (show i ∉ a from fun h => Finset.notMem_erase i s (ha h))]
      constructor <;> linarith only [l,u]
    rcases le_or_gt x (∑ j ∈ s.erase i, μ.p j) with enough|short
    · obtain ⟨a,ha,b⟩ := go c hx enough
      exact ⟨a,ha.trans (Finset.erase_subset _ _),b⟩
    have b : smaller μ i ≤ ∑ j ∈ s.erase i, μ.p j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hj => sub (Finset.mem_filter.mp hj).2) (fun j _ _ => μ.p.nonneg j)
    refine ⟨_,Finset.erase_subset i s,short.le,?_⟩
    linarith only [b,(le_min hx.2 skip.le).trans (gap i)]

theorem window_iff (d : 0 ≤ δ) (u : t ≤ 1) :
    Window μ t δ ↔ ∀ i, min t (μ.p i) ≤ smaller μ i + δ := by
  refine ⟨fun h => h.gaps d,?_⟩
  intro gap x hx
  obtain ⟨s,_,l,a⟩ := greedy d gap Finset.univ (fun _ _ _ _ => Finset.mem_univ _) hx
    (by rw [μ.p.sum_eq_one]; exact hx.2.trans u)
  exact ⟨_,⟨Finset.sum_nonneg fun j _ => μ.p.nonneg j,l⟩,event_sum.mpr ⟨s,rfl⟩,a⟩

end Rati.Condensation.NoisyParity.Masks.Stability
