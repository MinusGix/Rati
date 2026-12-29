/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankResponse
import Rati.Learning.CountTracking
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Ordinary counts for slowly changing ranks

The same rank that is uniform under the calibration weights can
have only point masses as limits of its unweighted empirical laws.
This result applies jointly to any continuous responses to the rank.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {x y p : ℝ}
open Occupation

variable {w q : ℕ → ℝ} {E : Type*} [MetricSpace E] {X : ℕ → E} {f : ℝ → E} {a : E}
open Tube
variable {T Z : ℕ → ℝ}

theorem uniform : UniformContinuous rank := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  obtain ⟨a, ha⟩ := eventually_atBot.mp (bot.eventually (gt_mem_nhds hε))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (top.eventually (lt_mem_nhds (sub_lt_self 1 hε)))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (continuous.continuousOn (s := Icc (a - 1) (b + 1)))) ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun {s t} h => ?_⟩
  have hl := (lt_min_iff.mp h).1
  rw [Real.dist_eq, abs_lt] at hl
  by_cases hs : s ≤ a - 1 ∨ t ≤ a - 1
  · have hs' : s ≤ a := by rcases hs with hs | hs <;> linarith only [hs, hl.2]
    have ht' : t ≤ a := by rcases hs with hs | hs <;> linarith only [hs, hl.1]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [ha _ hs', ha _ ht', (mem s).1, (mem t).1]
  by_cases ht : b + 1 ≤ s ∨ b + 1 ≤ t
  · have hs' : b ≤ s := by rcases ht with ht | ht <;> linarith only [ht, hl.1]
    have ht' : b ≤ t := by rcases ht with ht | ht <;> linarith only [ht, hl.2]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hb _ hs', hb _ ht', (mem s).2, (mem t).2]
  push Not at hs ht
  exact hd _ ⟨hs.1.le, ht.1.le⟩ _ ⟨hs.2.le, ht.2.le⟩ (lt_min_iff.mp h).2

theorem stable (h : Stable T Z)
    (he : Tendsto (fun i => q i - rank (Z i)) atTop (𝓝 0)) : Stable T q := by
  apply (h.map uniform).transfer
  simpa only [Function.comp_apply, Real.dist_eq, abs_zero] using he.abs

theorem reverse_stable (h : Stable T Z)
    (he : Tendsto (fun i => q i - rank (-(Z i))) atTop (𝓝 0)) : Stable T q :=
  stable (h.map uniformContinuous_neg) he

theorem Calibrated.response (h : Calibrated w q) (hw : Weights w)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) :
    Response w q q id :=
  ⟨hw, h, hq, continuousOn_id, by simp⟩

namespace Response
variable (h : Response w q X f) (hs : Stable T q)
include h hs

theorem stable : Stable T X :=
  (hs.mapOn h.unit (isCompact_Icc.uniformContinuousOn_of_continuous h.cont)).transfer h.error

variable (hc : Clock T) (hg : BoundedGain T)
include hc hg

theorem count_law [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
    (μ : ProbabilityMeasure E) :
    MapClusterPt μ atTop (countLaw X) ↔ ∃ p ∈ Icc (0 : ℝ) 1, pointLaw (f p) = μ := by
  constructor
  · intro ha
    obtain ⟨φ, hφ, ht⟩ := ha.tendsto_subseq
    obtain ⟨p, hp, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
      (x := q ∘ φ) (fun _ => h.unit _)
    have hv := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    exact ⟨p, hp, tendsto_nhds_unique ((h.stable hs).law hc hg hv (h.along hv hp he))
      (ht.comp hψ.tendsto_atTop)⟩
  rintro ⟨p, hp, rfl⟩
  obtain ⟨φ, hφ, he⟩ := (h.calibrated.cluster h.weights hp).tendsto_subseq
  have ht := hφ.tendsto_atTop
  exact MapClusterPt.of_comp ht ((h.stable hs).law hc hg ht (h.along ht hp he)).mapClusterPt

end Response

variable {w X Y : ℕ → ℝ}
variable {f : ℝ → ℝ}
namespace Response
variable (h : Response w q X f) (hs : Stable T q) (hc : Clock T) (hg : BoundedGain T)
include h hs hc hg

theorem count_mean :
    Response w q (mean count X) f := by
  have hb := Metric.isBounded_iff.mp (isCompact_Icc.image_of_continuousOn h.cont).isBounded
  obtain ⟨B, hB⟩ := hb
  have ht := (hs.mapOn h.unit (isCompact_Icc.uniformContinuousOn_of_continuous h.cont)).tracking
    hc hg ⟨B, fun i j => hB (mem_image_of_mem _ (h.unit i)) (mem_image_of_mem _ (h.unit j))⟩
  have he : Tendsto (fun i => X i - f (q i)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun _ => (dist_eq_norm _ _).ge) h.error
  have hh := (count_weights.mean_zero he).add ht
  rw [zero_add] at hh
  refine ⟨h.weights, h.calibrated, h.unit, h.cont, ?_⟩
  simp only [mean_sub, Function.comp_def, sub_add_sub_cancel] at hh
  simpa only [Real.dist_eq, abs_zero] using hh.abs

theorem count_prices
    (hf : StrictAntiOn f (Icc 0 1)) (hp : p ∈ Ioo (0 : ℝ) 1) :
    AllFrequencies count (fun i => X i < f p) := by
  have hl : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  exact (h.stable hs).all (P := fun x => x < f p) hc hg
    ((h.cluster _).mpr ⟨1, hr, rfl⟩) ((h.cluster _).mpr ⟨0, hl, rfl⟩)
    (gt_mem_nhds (hf (Ioo_subset_Icc_self hp) hr hp.2))
    ((lt_mem_nhds (hf hl (Ioo_subset_Icc_self hp) hp.1)).mono fun _ h' => h'.not_gt)

end Response
end Rati.Learning.NormalRank
