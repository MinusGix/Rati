/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DecisionBoundary
import Rati.Learning.ThresholdCurve
import RatiSLT.NormalBand

/-! # Threshold decisions with a limit increasing in absolute Gaussian score -/

noncomputable section
namespace Rati.SLT.NormalBand
open MeasureTheory Rati.Learning ProbabilityTheory Set Filter
open scoped Topology

variable {f : ℝ → ℝ} {x y : ℝ}

/-- Strict probability of a report being below a price. -/
def below (f : ℝ → ℝ) (x : ℝ) :=
  (gaussianReal 0 1).real {z | f z < x}

structure IncreasingReport (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  lt : ∀ {x y}, f x < f y ↔ |x| < |y|
  top : Tendsto f atTop atTop

namespace IncreasingReport

variable (h : IncreasingReport f)
include h

theorem no_tie (x : ℝ) : gaussianReal 0 1 {z | f z = x} = 0 := by
  rcases eq_empty_or_nonempty {z | f z = x} with he | ⟨b, hb⟩
  · rw [he, measure_empty]
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine measure_mono_null ?_ (measure_union_null (measure_singleton b) (measure_singleton (-b)))
  intro y hy
  have he : f y = f b := Eq.trans hy (Eq.symm hb)
  have ha : |y| = |b| := le_antisymm (le_of_not_gt fun h' => he.not_gt (h.lt.mpr h'))
    (le_of_not_gt fun h' => he.not_lt (h.lt.mpr h'))
  exact sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_eq_sq_iff_abs_eq_abs _ _).mpr ha)

theorem base (hx : x ≤ f 0) : below f x = 0 := by
  have he : {z | f z < x} = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have hh := h.lt.mp (lt_of_lt_of_le hz hx)
    exact (abs_nonneg z).not_gt (hh.trans_eq (abs_zero))
  rw [below, he, measureReal_empty]

theorem at_value (hx : 0 ≤ x) : below f (f x) = mass 0 x := by
  rw [below, centered]
  simp only [h.lt, abs_of_nonneg hx]

theorem preimage (hx : f 0 ≤ x) : ∃ b ≥ 0, f b = x := by
  obtain ⟨z, hz, hz'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (h.top.eventually (eventually_ge_atTop x))).exists
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc hz h.continuous.continuousOn
    (show x ∈ Icc (f 0) (f z) from ⟨hx, hz'⟩)
  exact ⟨b, hb.1, he⟩

theorem strict : StrictMonoOn (below f) (Ici (f 0)) := by
  intro x hx y hy hxy
  obtain ⟨b, hb, rfl⟩ := h.preimage hx
  obtain ⟨d, hd, rfl⟩ := h.preimage hy
  rw [h.at_value hb, h.at_value hd]
  have hh := h.lt.mp hxy
  rw [abs_of_nonneg hb, abs_of_nonneg hd] at hh
  exact NormalBand.strict hb hh

theorem interior (hx : f 0 < x) : below f x ∈ Ioo (0 : ℝ) 1 := by
  have hl := h.strict self_mem_Ici hx.le hx
  rw [h.base le_rfl] at hl
  obtain ⟨b, hb, rfl⟩ := h.preimage hx.le
  exact ⟨hl, (h.at_value hb).trans_lt (lt_one hb)⟩

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ι → Ω → ℝ} {L : Filter ι}

theorem of_pointwise {F : ι → ℝ → ℝ}
    (hm : ∀ i, Monotone (F i)) (hu : ∀ i x, F i x ∈ Icc (0 : ℝ) 1)
    (he : ∀ x ≥ f 0, Tendsto (fun i => F i x) L (𝓝 (below f x))) :
    ThresholdCurve L F (below f) (f 0) := by
  refine ⟨hm, hu, fun _ hx => h.base hx, he, h.strict, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := h.preimage hx
    rw [h.at_value hb]
    exact ⟨measureReal_nonneg, lt_one hb⟩
  obtain ⟨b, hb, he⟩ := realize hy.1 hy.2
  have hv : f 0 < f b := h.lt.mpr (by rwa [abs_zero, abs_of_pos hb])
  exact ⟨f b, hv.le, (h.at_value hb.le).trans he⟩

theorem curve (hw : TendstoInDistribution X L f (fun _ => P) (gaussianReal 0 1)) :
    ThresholdCurve L (fun i x => P.real {ω | X i ω < x}) (below f) (f 0) := by
  refine h.of_pointwise (fun _ _ _ hxy => measureReal_mono (fun _ hn => lt_of_lt_of_le hn hxy))
    (fun _ _ => ⟨measureReal_nonneg, measureReal_le_one⟩) fun x _ => ?_
  refine event_probability hw (s := Iio x) measurableSet_Iio ?_
  rw [frontier_Iio]
  exact h.no_tie x

end IncreasingReport
end Rati.SLT.NormalBand
