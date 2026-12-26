/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventSize

/-!
# The event probabilities of a uniform mask
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Weak Rati.Learning

variable {U : Type} [Fintype U] {μ : Law U} {x y : ℝ} {d : ℕ}

/-- Exactly the probabilities available to a uniform mask with d faces. -/
def EventGrid (μ : Law U) (d : ℕ) : Prop :=
  0 < d ∧ ∀ q : ℝ, HasEvent μ q ↔ ∃ k : ℕ, k ≤ d ∧ q = k / (d : ℝ)

theorem event_bounds (h : HasEvent μ x) : x ∈ Icc (0 : ℝ) 1 := by
  have low {t} (a : HasEvent μ t) : 0 ≤ t := by
    obtain ⟨u,rfl⟩ := a
    exact μ.mass_nonneg _ _
  exact ⟨low h,sub_nonneg.mp (low h.compl)⟩

theorem event_uniform (U : Type) [Fintype U] [Nonempty U]
    (h : HasEvent (uniform U) x) :
    ∃ k : ℕ, x = k / (Fintype.card U : ℝ) := by
  classical
  obtain ⟨u,rfl⟩ := h
  refine ⟨∑ i, if u i then 1 else 0,?_⟩
  rw [Law.mass,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  cases u i <;> simp [uniform]

theorem uniform_grid (U : Type) [Fintype U] [Nonempty U] :
    EventGrid (uniform U) (Fintype.card U) := by
  classical
  refine ⟨Fintype.card_pos,fun q => ?_⟩
  constructor
  · intro h
    obtain ⟨k,e⟩ := event_uniform U h
    refine ⟨k,?_,e⟩
    have a := e.symm.trans_le (event_bounds h).2
    rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos),one_mul] at a
    exact_mod_cast a
  rintro ⟨k,h,rfl⟩
  obtain ⟨s,_,e⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := U))
    (n := k) (by simpa)
  refine ⟨fun i => decide (i ∈ s),?_⟩
  simp [Law.mass,uniform,e,div_eq_mul_inv]

theorem EventGrid.add (g : EventGrid μ d) (a : HasEvent μ x) (b : HasEvent μ y) (cap : x + y ≤ 1) :
    HasEvent μ (x + y) := by
  obtain ⟨i,_,rfl⟩ := (g.2 _).mp a
  obtain ⟨j,_,rfl⟩ := (g.2 _).mp b
  rw [← add_div] at cap ⊢
  apply (g.2 _).mpr
  refine ⟨i+j,?_,by rw [Nat.cast_add]⟩
  rw [div_le_iff₀ (by exact_mod_cast g.1),one_mul] at cap
  exact_mod_cast cap

end Rati.Condensation.NoisyParity.Masks
