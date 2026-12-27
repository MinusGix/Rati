/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicSharp
import Rati.Learning.TwoStateBinaryBand

/-!
# Finite formulas for comparing attainable public messages

Only the two agreement rows of each observation enter the answer.
Compute the uniform worst guessing prior once, clip it, and evaluate
the chord formula there. For the binary restriction only two more
tests than there are reference outputs are needed.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState Rati.Math

variable (n : Noise) {Y Z : Type} [Fintype Y] [Fintype Z]
    {K : Channel (Bool × Bool) Y ℝ} {L : Channel (Bool × Bool) Z ℝ}

/-- The optimal value difference exists at every fixed number
of actions, independently of attainability. -/
theorem maximum (K : Channel (Bool × Bool) Y ℝ) (L : Channel (Bool × Bool) Z ℝ)
    (A : Type) [Fintype A] [Nonempty A] : ∃ r, IsGreatest (values n A K L) r := by
  have p : ∀ w ∈ ({(prior n).prob} : Set (Bool × Bool → ℝ)), ∀ x, 0 ≤ w x := by
    simpa using (prior n).nonneg
  have k := compact_tests (A := A) p isCompact_singleton
  have h : (tests (A := A) {(prior n).prob}).Nonempty :=
    ⟨fun _ _ => 0,_,mem_singleton _,fun x _ => ⟨le_rfl,(prior n).nonneg x⟩⟩
  obtain ⟨u,f,g⟩ := k.exists_isMaxOn h
    ((continuous_optimum L).sub (continuous_optimum K)).continuousOn
  refine ⟨_,(weighted_values n A _).mpr ⟨u,f,rfl⟩,fun r b => ?_⟩
  obtain ⟨v,a,rfl⟩ := (weighted_values n A r).mp b
  exact g a

theorem best_knot (K : Channel (Bool × Bool) Y ℝ) (L : Channel (Bool × Bool) Z ℝ) :
    ∃ i, ∀ j, height (diagonal K) (diagonal L) j ≤ height (diagonal K) (diagonal L) i := by
  obtain ⟨i,e⟩ := finMax_exists (height (diagonal K) (diagonal L))
  exact ⟨i,fun j => (le_finMax _ j).trans_eq e⟩

variable [Nonempty Y] [Nonempty Z] (k : Available n K) (l : Available n L)
include k l

theorem compute_binary :
    IsGreatest (values n Bool K L)
      (binaryPrice (diagonal K) (diagonal L) (1 / 2 - n.p) (1 / 2) (1 - n.p)) := by
  have s (ε) := (binary_iff n k l (ε := ε)).trans
    (binary_band_iff (by linarith only [n.small]) (by linarith only [n.pos])
      (by linarith only [n.small]) (diagonal K) (diagonal L))
  obtain ⟨t,m,u⟩ := maximum n K L Bool
  have e := ((s _).mp u).antisymm ((s _).mpr le_rfl m)
  exact e.symm ▸ (show IsGreatest (values n Bool K L) t from ⟨m,u⟩)

theorem compute_full {i} (g : ∀ j, height (diagonal K) (diagonal L) j ≤
    height (diagonal K) (diagonal L) i) :
    let t := clip ((1 / 2 - n.p) / (1 - n.p)) ((1 / 2) / (1 - n.p)) (knot (diagonal K) i)
    IsGreatest (K.gains L (prior n).prob)
      ((1 - n.p) * roof (knot (diagonal K)) (height (diagonal K) (diagonal L)) t) := by
  rw [gains_band n k l]
  exact (band_max _ _ (l := 1 / 2 - n.p) (h := 1 / 2) (by linarith only [n.small])
    (by linarith only [n.pos]) (by linarith only [n.small]) (mass_pos n) g).2.2

end Rati.Condensation.NoisyParity.Words.Public
