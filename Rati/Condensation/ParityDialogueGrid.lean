/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueModel
import Rati.Condensation.ParityParallelGrid
import Rati.Condensation.ParityParallelSpectrum

/-!
# Exact one-reply feasibility on two probability grids
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local Parallel TwoReader

variable {U V : Type} [Fintype U] [Fintype V] {n : Noise} {z : ℝ × ℝ × ℝ}
  {μ : Law U} {ν : Law V} {d e : ℕ}

/-- On complete probability grids, a pair of marks suffices even
with the original laws fixed and all budgets different. -/
theorem grid_iff (g : EventGrid μ d) (h : EventGrid ν e) :
    (∃ w ∈ available n μ ν, w ≤ z) ↔
      ∃ i j : ℕ, i ≤ d ∧ j ≤ e ∧ prices n (i / (d : ℝ)) (j / (e : ℝ)) ≤ z := by
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,push,dec,ex,rfl⟩,le⟩
    obtain ⟨q,a,r,b,k⟩ := Dialogue.compress push dec ex
    obtain ⟨i,l,rfl⟩ := (g.2 _).mp (a.event g)
    obtain ⟨j,m,rfl⟩ := (h.2 _).mp (b.event h)
    exact ⟨i,j,l,m,k.trans le⟩
  rintro ⟨i,j,l,m,k⟩
  exact ⟨_,Dialogue.marks n ((g.2 _).mpr ⟨i,l,rfl⟩) ((h.2 _).mpr ⟨j,m,rfl⟩),k⟩

/-- Replacing the two grids by laws containing the same event
probabilities preserves every feasible one-reply budget. -/
theorem grid_transfer {W Z : Type} [Fintype W] [Fintype Z] {σ : Law W} {τ : Law Z}
    (g : EventGrid μ d) (h : EventGrid ν e) (a : Supplies μ σ) (b : Supplies ν τ)
    (k : z ∈ available n μ ν) : ∃ w ∈ available n σ τ, w ≤ z := by
  obtain ⟨i,j,l,m,v⟩ := (grid_iff g h).mp ⟨_,k,le_rfl⟩
  exact ⟨_,Dialogue.marks n (a _ ((g.2 _).mpr ⟨i,l,rfl⟩)) (b _ ((h.2 _).mpr ⟨j,m,rfl⟩)),v⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
