/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelRealize
import Rati.Condensation.ParityParallelCode

/-!
# Four event sizes for exact separate budget feasibility
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local TwoReader

variable {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
  {μ : Law U} {ν : Law V} {σ : Law W} {τ : Law Z} {n : Noise} {d e : ℕ}

/-- Every separate budget feasible with μ and ν remains feasible
with σ and τ. Different codes may meet the different budgets. -/
def Reproduces (n : Noise) (μ : Law U) (ν : Law V) (σ : Law W) (τ : Law Z) : Prop :=
  ∀ z ∈ available n μ ν, ∃ w ∈ available n σ τ, w ≤ z

/-- The second law supplies every event size of the first. -/
def Supplies (μ : Law U) (σ : Law W) :=
  ∀ q, Weak.HasEvent μ q → Weak.HasEvent σ q

/-- Four event probabilities suffice, two per reader. Neither new
mask atoms nor enlarged alphabets enter this fixed-law converse. -/
theorem reveal_iff {z : ℝ × ℝ × ℝ} :
    (∃ w ∈ available n μ ν, w ≤ z) ↔
      ∃ q r s t, CanReveal μ q r ∧ CanReveal ν s t ∧ revealCosts n q r s t ≤ z := by
  constructor
  · rintro ⟨w,ok,le⟩
    obtain ⟨c,k⟩ := code_le ok
    obtain ⟨q,r,s,t,u,v,h⟩ := reduce_pair μ ν c.1 c.2
    exact ⟨q,r,s,t,u,v,(h n).trans (k.trans le)⟩
  rintro ⟨q,r,s,t,u,v,h⟩
  exact ⟨_,reveals n u v,h⟩

/-- A minimizing pair of three-label messages exists for every
fixed pair of private laws. -/
theorem reveal_minimum (n : Noise) (μ : Law U) (ν : Law V) :
    ∃ q r s t, CanReveal μ q r ∧ CanReveal ν s t ∧
      IsLeast (maxExcess '' available n μ ν) (maxExcess (revealCosts n q r s t)) := by
  obtain ⟨c,k⟩ := fixed_min n μ ν
  obtain ⟨q,r,s,t,u,v,h⟩ := reduce_pair μ ν c.1 c.2
  exact ⟨q,r,s,t,u,v,⟨_,reveals n u v,rfl⟩,
    fun _ hx => (maxExcess_mono (h n)).trans (k.2 hx)⟩

theorem Supplies.reveals {q r : ℝ} (h : Supplies μ σ) (a : CanReveal μ q r) :
    CanReveal σ q r := ⟨h _ a.1,h _ a.2.1,a.2.2⟩

/-- Inclusion of the two event spectra suffices for every noise.
The events for the two slices can be realized independently. -/
theorem reproduce (a : Supplies μ σ) (b : Supplies ν τ) (n : Noise) :
    Reproduces n μ ν σ τ := by
  intro z h
  obtain ⟨q,r,s,t,u,v,le⟩ := reveal_iff.mp ⟨z,h,le_rfl⟩
  exact ⟨_,reveals n (a.reveals u) (b.reveals v),le⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
