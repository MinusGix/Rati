/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.JointLearning

/-!
# Which decisions can be learned from retained actions?

For arbitrary hidden states and metric targets, pointwise consistency
in probability from all actions is equivalent to almost sure recovery
using only two integers. The criterion is a factorization on the
observable pairs with a separable image and relatively Fσ preimages
of opens. No topology or prior on the hidden states is required.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryEvidence Filter Set MeasureTheory TopologicalSpace
open scoped Topology

variable {Θ Y : Type*} [MetricSpace Y] {p : Θ → ℝ × ℝ} {g : Θ → Y}

theorem factors.strongCode (h : factors p g) (hp : ∀ θ, admissiblePair (p θ)) :
    strongCode p g := by
  obtain ⟨f, he, hs, hf⟩ := h
  let q := representative ∘ p
  by_cases hn : (range q).Nonempty
  · have hm : IsSeparable (f '' range q) := by
      refine hs.mono ?_
      rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
      exact ⟨θ, (he θ).symm⟩
    obtain ⟨D, hd⟩ := hf.recover hm hn Ages.radius_zero
    refine ⟨fun n m => D n (locate n m), fun θ => ?_⟩
    filter_upwards [ae_locate (hp θ)] with s hu
    rw [← he θ]
    exact hd _ (mem_range_self θ)
      (fun n => locate n (pack n (ProbDist.samplePrefix n s))) hu
  exact ⟨fun _ _ => f (0,0), fun θ => (hn ⟨q θ, mem_range_self _⟩).elim⟩

theorem pointwise_iff (hp : ∀ θ, admissiblePair (p θ)) :
    pointwise p g ↔ factors p g :=
  ⟨pointwise.factors, fun h => h.strongCode hp |>.pointwise⟩

theorem strongCode_iff (hp : ∀ θ, admissiblePair (p θ)) :
    strongCode p g ↔ pointwise p g :=
  ⟨strongCode.pointwise, fun h => h.factors.strongCode hp⟩

/-- The same decoder works on any realization of the experiment. -/
theorem strongCode.any_sample (h : strongCode p g) :
    ∃ D : ∀ n, Code n → Y, ∀ θ, ∀ {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} {X : ℕ → Ω → Bool},
      IsProbeSample P (fun i => decay (p θ).2 (i + 1)) (p θ).1 X →
        ∀ᵐ ω ∂P, Tendsto (fun n => D n (pack n (history X n ω))) atTop (𝓝 (g θ)) := by
  obtain ⟨D, hd⟩ := h
  exact ⟨D, fun θ _ _ _ _ hX => (stream_preserving hX).quasiMeasurePreserving.ae (hd θ)⟩

theorem factor_through (hp : ∀ θ, admissiblePair (p θ))
    {f : ℝ × ℝ → Y} (he : ∀ θ, f (representative (p θ)) = g θ)
    (hs : IsSeparable (range g)) (hf : LebesgueOneOn f domain) :
    strongCode p g := by
  apply factors.strongCode _ hp
  refine ⟨f, he, hs, fun U ho => ?_⟩
  obtain ⟨C, hc, ht⟩ := hf U ho
  refine ⟨C, hc, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact ht _ (representative_mem (hp θ))

end Rati.SLT.DiscountProbe.Ages.SpeedBand
