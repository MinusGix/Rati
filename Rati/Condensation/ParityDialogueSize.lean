/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueLaws
import Rati.Condensation.ParityDialogueRange

/-!
# Minimum mask alphabets with a reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority

open Weak (HasEvent)
variable {n : Noise} {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}

private theorem two (μ : Law U) {q : ℝ} (h : HasEvent μ q) (p : q ∈ Ioo (0 : ℝ) 1) :
    2 ≤ Fintype.card U := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨i,a⟩ := (μ.mass_pos_iff f true).mp p.1
  have k : μ.mass f false + μ.mass f true = 1 := by
    rw [Law.mass,Law.mass,← Finset.sum_add_distrib,← μ.p.sum_eq_one]
    exact Finset.sum_congr rfl fun i _ => by cases f i <;> simp
  obtain ⟨j,b⟩ := (μ.mass_pos_iff f false).mp (by linarith only [k,p.2])
  have ne : i ≠ j := fun e => by simp [e,b] at a
  classical
  simpa [ne] using Finset.card_le_univ ({i,j} : Finset U)

/-- The first sender always needs randomness. The second can go
without it exactly up to and including the switch. -/
theorem sizes (h : Attains n μ ν) :
    2 ≤ Fintype.card U ∧ (switchNoise.p < n.p → 2 ≤ Fintype.card V) := by
  obtain ⟨q,r,w,l,k⟩ := optimal_iff.mp h
  rcases w with ⟨lo,rfl,rfl⟩|⟨_,p⟩
  · exact ⟨two μ l (full_unit n),fun hi => (lo.not_gt hi).elim⟩
  exact ⟨two μ l p.first,fun _ => two ν k p.second⟩

theorem one_sided (n : Noise) : (∃ μ : Law Bool, Attains n μ (uniform Unit)) ↔
    n.p ≤ switchNoise.p := by
  constructor
  · rintro ⟨μ,h⟩
    exact le_of_not_gt fun hi => by simpa using (sizes h).2 hi
  intro lo
  obtain ⟨μ,a⟩ := HasEvent.binary (Ioo_subset_Icc_self (full_unit n))
  exact ⟨μ,(full_law lo).mpr a⟩

theorem identical_lower (hi : switchNoise.p < n.p) (h : Attains n μ μ) :
    3 ≤ Fintype.card U := by
  obtain ⟨q,r,p⟩ := pin_of_strict n (after hi)
  obtain ⟨a,b⟩ := (partial_laws hi p).mp h
  exact Weak.three_points a b p.first.1 p.ordered p.sum_small

theorem common_binary (n : Noise) :
    (∃ μ : Law Bool, Attains n μ μ) ↔ n.p ≤ switchNoise.p := by
  constructor
  · rintro ⟨μ,h⟩
    exact le_of_not_gt fun hi => by simpa using identical_lower hi h
  intro lo
  obtain ⟨μ,a⟩ := HasEvent.binary (Ioo_subset_Icc_self (full_unit n))
  exact ⟨μ,(full_law lo).mpr a⟩

theorem common_ternary (n : Noise) : ∃ μ : Law (Option Bool), Attains n μ μ := by
  obtain ⟨q,i,r,j,e⟩ := value_marks n
  obtain ⟨μ,k⟩ := HasEvent.common i j
  exact ⟨μ,optimal_iff.mpr ⟨_,_,(phase n i j).mp e,k⟩⟩

theorem distinct_coins (hi : switchNoise.p < n.p) :
    ∃ μ ν : Law Bool, Attains n μ ν ∧ μ ≠ ν := by
  obtain ⟨q,r,p⟩ := pin_of_strict n (after hi)
  obtain ⟨μ,a⟩ := HasEvent.binary (Ioo_subset_Icc_self p.first)
  obtain ⟨ν,b⟩ := HasEvent.binary (Ioo_subset_Icc_self p.second)
  have k : Attains n μ ν := (partial_laws hi p).mpr ⟨a,b⟩
  refine ⟨μ,ν,k,fun e => ?_⟩
  rw [e] at k
  exact hi.not_ge ((common_binary n).mp ⟨ν,k⟩)

end Rati.Condensation.NoisyParity.Masks.Dialogue
