/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventLaws

/-!
# When two event probabilities need three atoms
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Weak

section

variable {U : Type} [Fintype U] {μ : Law U} {x : ℝ}

theorem HasEvent.atom (a : HasEvent μ x) (pos : 0 < x) : ∃ i, μ.p i ≤ x := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨i,hi⟩ := (μ.mass_pos_iff u true).mp pos
  refine ⟨i,?_⟩
  unfold Law.mass
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
  · simp [hi]
  split <;> simp [μ.p.nonneg]

theorem atom_hasEvent (μ : Law U) (i : U) : HasEvent μ (μ.p i) := by
  classical
  exact ⟨fun j => decide (j = i),by simp [Law.mass]⟩

end

namespace Weak

variable {U : Type} [Fintype U] {μ : Law U} {q r : ℝ}

theorem HasEvent.compl (h : HasEvent μ q) : HasEvent μ (1-q) := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨fun i => !u i,eq_sub_iff_add_eq.mpr ?_⟩
  rw [Law.mass,Law.mass,← Finset.sum_add_distrib,← μ.p.sum_eq_one]
  apply Finset.sum_congr rfl
  intro i _
  cases u i <;> simp

/-- Two distinct positive event probabilities whose sum is below one
require at least three points. Pick a point in the first event, one
in the second outside the first, and one outside both. -/
theorem three_points (a : HasEvent μ q) (b : HasEvent μ r)
    (pos : 0 < q) (lt : q < r) (small : q + r < 1) : 3 ≤ Fintype.card U := by
  classical
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  obtain ⟨i,ui⟩ := (μ.mass_pos_iff u true).mp pos
  obtain ⟨j,uj,vj⟩ : ∃ j, u j = false ∧ v j = true := by
    by_contra! none
    apply lt.not_ge
    apply Finset.sum_le_sum
    intro j _
    cases e : u j with
    | false => simp [none j e]
    | true => cases v j <;> simp [μ.p.nonneg]
  obtain ⟨k,uk,vk⟩ : ∃ k, u k = false ∧ v k = false := by
    by_contra! none
    apply small.not_ge
    rw [Law.mass,Law.mass,← Finset.sum_add_distrib,← μ.p.sum_eq_one]
    apply Finset.sum_le_sum
    intro k _
    cases e : u k with
    | false => cases f : v k <;> simp_all
    | true => cases v k <;> simp [μ.p.nonneg]
  have ij : i ≠ j := fun e => by simp [e,uj] at ui
  have ik : i ≠ k := fun e => by simp [e,uk] at ui
  have jk : j ≠ k := fun e => by simp [e,vk] at vj
  simpa [ij,ik,jk] using (Finset.card_le_univ ({i,j,k} : Finset U))

theorem three_of_distinct (a : HasEvent μ q) (b : HasEvent μ r)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (ne : q ≠ r) (nc : q + r ≠ 1) : 3 ≤ Fintype.card U := by
  rcases lt_or_gt_of_ne nc with lt|gt
  · rcases lt_or_gt_of_ne ne with u|v
    · exact three_points a b hq.1 u lt
    exact three_points b a hr.1 v (by rwa [add_comm])
  rcases lt_or_gt_of_ne ne with u|v
  · exact three_points b.compl a.compl (sub_pos.mpr hr.2)
      (sub_lt_sub_left u 1) (by linarith only [gt])
  exact three_points a.compl b.compl (sub_pos.mpr hq.2)
    (sub_lt_sub_left v 1) (by linarith only [gt])

/-- Two nontrivial probabilities fit one binary law precisely when
they are equal or complementary. -/
theorem common_binary (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∃ μ : Law Bool, HasEvent μ q ∧ HasEvent μ r) ↔ q = r ∨ q + r = 1 := by
  constructor
  · rintro ⟨μ,a,b⟩
    by_contra! h
    simpa using three_of_distinct a b hq hr h.1 h.2
  obtain ⟨μ,a⟩ := HasEvent.binary (Ioo_subset_Icc_self hq)
  rintro (e|e)
  · exact ⟨μ,a,e ▸ a⟩
  exact ⟨μ,a,(show 1-q = r by linarith only [e]) ▸ a.compl⟩

end Weak

theorem event_bounds {U : Type} [Fintype U] {μ : Law U} {x : ℝ}
    (h : HasEvent μ x) : x ∈ Icc (0 : ℝ) 1 := by
  have low {t} (a : HasEvent μ t) : 0 ≤ t := by
    obtain ⟨u,rfl⟩ := a
    exact μ.mass_nonneg _ _
  exact ⟨low h,sub_nonneg.mp (low h.compl)⟩

end Rati.Condensation.NoisyParity.Masks
