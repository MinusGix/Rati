/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScoreGrowth
import RatiSLT.FinitePosterior

/-! # Signal recovery at arbitrary true signals under feedback

For a bounded loss that becomes small near the true signal, a
nonzero prior loss and local prior mass give a pathwise criterion
even if the decision to stop gathering information uses the data.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {f g : W → ℝ}

def signalPosterior (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (μ : Measure W) (S : Set W) (g f : W → ℝ) (n : ℕ) :=
  posteriorMean μ S g (fun w => H.signalLikelihood X n ω (f w))

structure SignalPath (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) : Prop where
  bounded : H.Bounded
  grow : H.Growing X ω
  upper : LILUpper (fun n => H.scorePath u X n ω) (fun n => H.timePath X n ω)

namespace SignalPath
variable (h : H.SignalPath u X ω)
include h

theorem strength_top : Tendsto (fun n => strength (H.designs X ω n)) atTop atTop := by
  rw [designs_eq, cumulative_diverges_iff]
  exact (H.growing_iff X ω).mp h.grow

theorem score_strength :
    Tendsto (fun n => H.scorePath u X n ω / strength (H.designs X ω n)) atTop (𝓝 0) := by
  refine (h.upper.sublinear_shift h.grow 2).congr fun n => ?_
  rw [timePath_eq, add_sub_cancel_left, designs_eq]

theorem recovers (hu : |u| ≤ 1) (hS : MeasurableSet S) (hm : μ S ≠ ∞)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hl : HasLocalMass μ S f u)
    (hc : ∀ c > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w ∈ S, |f w - u| ≤ r → g w ≤ c) :
    Tendsto (H.signalPosterior X ω μ S g f) atTop (𝓝 0) :=
  designCost_recovers_signal hS hm hg hg' hf hb hu hl hc (D := H.designs X ω)
    (fun _ => h.bounded.probes_le _) h.strength_top (x := records X ω) h.score_strength

end SignalPath

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_signal_path (hx : Follows P H u X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.SignalPath u X ω := by
  filter_upwards [hx.ae_lil_upper] with ω hh ht using ⟨hb, ht, hh ht⟩

theorem Follows.ae_alternative (hx : Follows P H u X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.SignalPath u X ω ∨ ∃ z, H.FinitePath u X ω z := by
  filter_upwards [hx.ae_signal_path hb, hx.ae_finite] with ω hg hf
  exact (em (H.Growing X ω)).imp hg hf

theorem Follows.ae_signal_iff (hx : Follows P H u X) (hH : H.Bounded)
    (hu : |u| ≤ 1) (hS : MeasurableSet S) (hm : μ S ≠ ∞)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hl : HasLocalMass μ S f u)
    (hc : ∀ c > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w ∈ S, |f w - u| ≤ r → g w ≤ c) :
    ∀ᵐ ω ∂P, Tendsto (H.signalPosterior X ω μ S g f) atTop (𝓝 0) ↔
      H.Growing X ω ∨ posteriorMean μ S g 1 = 0 := by
  obtain ⟨_, hs, _, ht, _⟩ := hl 1 zero_lt_one
  filter_upwards [hx.ae_alternative hH] with ω hh
  rcases hh with h | ⟨z, h⟩
  · exact iff_of_true (h.recovers hu hS hm hg hg' hf hb hl hc) (Or.inl h.grow)
  rw [or_iff_right h.not_growing]
  exact h.cost_zero_iff hu hS hm (ht.trans_le (measure_mono hs)) hg hg' hf hb

end Rati.SLT.DiscountProbe.ProbePlan
