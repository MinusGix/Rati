/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OccupationMeasure

/-! # Transferring a pathwise distribution to approximate reports

A vanishing pointwise error in the reported values preserves weak
convergence of the weighted empirical measures. The comparison is
valid for vector reports and arbitrary continuity sets.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}
open ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {X Y : ℕ → E} {G : ℝ → E}

def SampleLimit (w : ℕ → ℝ) (X : ℕ → E) (G : ℝ → E) :=
  TendstoInDistribution (fun _ => X) atTop G (sample w) (gaussianReal 0 1)

namespace SampleLimit

theorem transfer (h : SampleLimit w X G) (hw : Weights w)
    (hd : Tendsto (fun i => dist (Y i) (X i)) atTop (𝓝 0)) : SampleLimit w Y G := by
  unfold SampleLimit at *
  refine ⟨fun _ => Measurable.of_discrete.aemeasurable, h.aemeasurable_limit, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro φ hb ⟨L, hL⟩
  have he := tendsto_iff_forall_lipschitz_integral_tendsto.mp h.tendsto φ hb ⟨L, hL⟩
  have hh : Tendsto (fun i => φ (Y i) - φ (X i)) atTop (𝓝 0) := by
    have ht := hd.const_mul (L : ℝ)
    rw [mul_zero] at ht
    refine squeeze_zero_norm (fun i => ?_) ht
    rw [← dist_eq_norm]
    exact hL.dist_le_mul _ _
  have hu := (hw.mean_zero hh).add he
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [hw.positive] with n hn
  change _ + (∫ x, φ x ∂(sample w n).map X) = ∫ x, φ x ∂(sample w n).map Y
  rw [integral_map Measurable.of_discrete.aemeasurable hL.continuous.aestronglyMeasurable,
    integral_map Measurable.of_discrete.aemeasurable hL.continuous.aestronglyMeasurable,
    sample_integral hw hn, sample_integral hw hn, mean_sub, sub_add_cancel]

theorem event (h : SampleLimit w X G) (hw : Weights w)
    {s : Set E} (hs : MeasurableSet s) (hb : gaussianReal 0 1 (G ⁻¹' frontier s) = 0) :
    Tendsto (fraction w (fun i => X i ∈ s)) atTop (𝓝 ((gaussianReal 0 1).real (G ⁻¹' s))) := by
  unfold SampleLimit at h
  have hz : (gaussianReal 0 1).map G (frontier s) = 0 := by
    rwa [Measure.map_apply_of_aemeasurable h.aemeasurable_limit isClosed_frontier.measurableSet]
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hz
  change Tendsto (fun n => (sample w n).map X s) atTop (𝓝 ((gaussianReal 0 1).map G s)) at hh
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hs] at hh
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hh).congr' ?_
  filter_upwards [hw.positive] with n hn
  rw [Function.comp_apply, Measure.map_apply Measurable.of_discrete hs]
  exact sample_fraction hw hn _

end SampleLimit

theorem HasNormalMoments.report (h : HasNormalMoments w z) (hw : Weights w) (hg : Continuous G)
    (he : Tendsto (fun i => dist (X i) (G (z i))) atTop (𝓝 0)) : SampleLimit w X G := by
  have hh : SampleLimit w (G ∘ z) G := (h.distribution hw).continuous_comp hg
  exact hh.transfer hw he

theorem HasNormalMoments.frequency (h : HasNormalMoments w z) (hw : Weights w)
    {s : Set ℝ} (hs : MeasurableSet s) (hb : gaussianReal 0 1 (frontier s) = 0) :
    Tendsto (fraction w (fun i => z i ∈ s)) atTop (𝓝 ((gaussianReal 0 1).real s)) := by
  have he : SampleLimit w z id := h.distribution hw
  exact he.event hw hs hb

end Rati.Learning.Occupation
