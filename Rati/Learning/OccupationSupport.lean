/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OccupationLimit

/-! # A Gaussian report visits the image of every continuity point

Weak convergence of weighted empirical distributions implies
recurrence at all points of the support. In the Gaussian
representation it suffices to check continuity of the report at
a single preimage. The weights can vary with the observed path.
-/

noncomputable section
namespace Rati.Learning.Occupation
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

variable {w : ℕ → ℝ} {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {X : ℕ → E} {G : ℝ → E}

theorem Weights.absent (hw : Weights w) {p : ℕ → Prop}
    (hp : ∀ᶠ i in atTop, ¬p i) : Tendsto (fraction w p) atTop (𝓝 0) := by
  classical
  apply hw.mean_zero
  exact tendsto_const_nhds.congr' (hp.mono fun i hi => (ite_eq_right hi).symm)

namespace SampleLimit
variable (h : SampleLimit w X G) (hw : Weights w)
include h hw

theorem visits {s : Set E} (hs : IsOpen s) (hp : 0 < gaussianReal 0 1 (G ⁻¹' s)) :
    ∃ᶠ i in atTop, X i ∈ s := by
  intro ha
  have he := hw.absent (p := fun i => X i ∈ s) ha
  have ht : Tendsto (fun n => (sample w n).map X s) atTop (𝓝 0) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp he
    rw [ENNReal.ofReal_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hw.positive] with n hn
    rw [Function.comp_apply, ← sample_fraction hw hn, Measure.map_apply Measurable.of_discrete
      hs.measurableSet, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  unfold SampleLimit at h
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hs
  change (gaussianReal 0 1).map G s ≤ liminf (fun n => (sample w n).map X s) atTop at hh
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hs.measurableSet, ht.liminf_eq] at hh
  exact hp.not_ge hh

theorem cluster_at {z : ℝ} (hc : ContinuousAt G z) : MapClusterPt (G z) atTop X := by
  refine mapClusterPt_iff_frequently.mpr fun s hs => ?_
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp hs
  refine (h.visits hw ho ?_).mono fun _ hu => hU hu
  have hv : 0 < volume (G ⁻¹' U) :=
    volume.measure_pos_of_mem_nhds (hc (ho.mem_nhds hz))
  exact pos_iff_ne_zero.mpr fun h₀ =>
    hv.ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero h₀)

end SampleLimit

theorem HasNormalMoments.recurrent {z : ℕ → ℝ} (h : HasNormalMoments w z) (hw : Weights w)
    (a : ℝ) : MapClusterPt a atTop z :=
  SampleLimit.cluster_at (h.distribution hw) hw (z := a) continuousAt_id
end Rati.Learning.Occupation
