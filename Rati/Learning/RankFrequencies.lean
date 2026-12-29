/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.NormalRank
import Rati.Learning.JointFrequency

/-! # Uniform empirical ranks on a single path

Both strict and weak thresholds have the same limiting frequencies.
Uniform convergence includes thresholds picked after inspecting the
entire finite history.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {x y p : ℝ}
open Occupation

variable {w X Y : ℕ → ℝ}

def Calibrated (w X : ℕ → ℝ) := SampleLimit w X rank

theorem of_rank (hw : Weights w) (h : HasNormalMoments w Y)
    (he : Tendsto (fun i => X i - rank (Y i)) atTop (𝓝 0)) :
    Calibrated w X := by
  apply h.report hw continuous
  simpa only [Real.dist_eq, abs_zero] using he.abs

theorem of_reverse (hw : Weights w) (h : HasNormalMoments w Y)
    (he : Tendsto (fun i => X i - rank (-Y i)) atTop (𝓝 0)) :
    Calibrated w X := by
  have hm : SampleLimit w X (rank ∘ fun z => -z) :=
    h.report hw (continuous.comp continuous_neg) (by
      simpa only [Real.dist_eq, Function.comp_apply, abs_zero] using he.abs)
  have hh : (gaussianReal 0 1).map (rank ∘ fun z => -z) = (gaussianReal 0 1).map rank := by
    rw [← Measure.map_map continuous.measurable measurable_neg, gaussianReal_map_neg, neg_zero]
  unfold SampleLimit at hm
  refine ⟨hm.forall_aemeasurable, continuous.measurable.aemeasurable, ?_⟩
  have ht := hm.tendsto
  rw! [hh] at ht
  exact ht

namespace Calibrated
variable (h : Calibrated w X) (hw : Weights w)
include h hw

theorem intervals (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fraction w (fun i => X i < p)) atTop (𝓝 p) ∧
    Tendsto (fraction w (fun i => X i ≤ p)) atTop (𝓝 p) := by
  constructor
  · have he := SampleLimit.event h hw (s := Iio p) measurableSet_Iio
      (by rw [frontier_Iio, no_tie])
    rw [below hp] at he
    exact he
  have he := SampleLimit.event h hw (s := Iic p) measurableSet_Iic
    (by rw [frontier_Iic, no_tie])
  rw [at_most hp] at he
  exact he

theorem strict_curve :
    TendstoUniformlyOn (fun n t => fraction w (fun i => X i < t) n) id atTop (Icc 0 1) := by
  apply QuantileCurve.uniform
  refine ⟨Eventually.of_forall (fun n =>
    ⟨fun _ _ _ _ hxy => fraction_mono hw.nonneg (fun _ hi => lt_of_lt_of_le hi hxy) n,
      fun _ _ => fraction_mem hw.nonneg _ n⟩), monotone_id.monotoneOn _, mapsTo_id _,
    fun t ht => ⟨t, Ioo_subset_Icc_self ht, rfl, (h.intervals hw ht).1⟩⟩

theorem weak_curve :
    TendstoUniformlyOn (fun n t => fraction w (fun i => X i ≤ t) n) id atTop (Icc 0 1) := by
  apply QuantileCurve.uniform
  refine ⟨Eventually.of_forall (fun n =>
    ⟨fun _ _ _ _ hxy => fraction_mono hw.nonneg (fun _ hi => le_trans hi hxy) n,
      fun _ _ => fraction_mem hw.nonneg _ n⟩), monotone_id.monotoneOn _, mapsTo_id _,
    fun t ht => ⟨t, Ioo_subset_Icc_self ht, rfl, (h.intervals hw ht).2⟩⟩

theorem cluster (hp : p ∈ Icc (0 : ℝ) 1) : MapClusterPt p atTop X := by
  have he : Ioo (0 : ℝ) 1 ⊆ {x | ClusterPt x (map X atTop)} := by
    intro y hy
    obtain ⟨z, rfl⟩ := onto hy
    exact SampleLimit.cluster_at h hw (continuous.continuousAt (x := z))
  have hh := closure_minimal he isClosed_setOfPred_clusterPt
  rw [closure_Ioo zero_ne_one] at hh
  exact hh hp

theorem band (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    Tendsto (fraction w (fun i => X i ∈ Icc x y)) atTop (𝓝 (y - x)) := by
  refine (((h.weak_curve hw).tendsto_at hy).sub
    ((h.strict_curve hw).tendsto_at hx)).congr fun n => ?_
  exact le_antisymm
    (fraction_sub_le hw.nonneg (fun _ hi hn => ⟨not_lt.mp hn, hi⟩) n)
    (fraction_diff hw.nonneg (fun _ hi => hi.2) (fun _ hi => not_lt.mpr hi.1)
      (fun _ hi => le_trans hi.le hxy) n)

end Calibrated
end Rati.Learning.NormalRank
