/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SlabVariation
import RatiSLT.EndpointBayesFactor
import RatiSLTExamples.PredictionConflict

/-! # Same limiting beliefs, opposite decisions

Different ways to distribute a given displacement of the mean
give mutually singular alternatives away from the common atom.
Their posterior distance and their priced decision costs can
therefore be compared on exactly the same histories.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {ρ : ProbabilityMeasure Population}
open SingularLearningTheory Real
variable {p z t : unitInterval} {δ : ℝ}

theorem meanGap_positive (μ : Population) (h : μ ≠ point high) : 0 < meanGap μ := by
  have hh := (unitLoss_nonneg true μ).lt_of_ne (Ne.symm (mt (unitLoss_zero μ).mp h))
  linarith only [hh, (costly_range μ).2]

theorem equalMeanSlab_singular (h : z ≠ t) {σ τ : ProbabilityMeasure unitInterval}
    (hσ : ∀ᵐ u ∂(σ : Measure unitInterval), u.val ∈ Ioo (0 : ℝ) 1) :
    (equalMeanSlab σ z : Measure Population) ⟂ₘ (equalMeanSlab τ t : Measure Population) := by
  let s := {μ : Population | unitLoss true μ = 4 * (meanGap μ / 2) ^ (1 + t.val)}
  have hs : MeasurableSet s := measurableSet_eq_fun
    (show Measurable (unitLoss true) from prediction.costly_continuous.measurable)
    (measurable_const.mul ((continuous_meanGap.div_const 2).rpow_const
      (fun _ => Or.inr (add_nonneg zero_le_one t.property.1))).measurable)
  refine ⟨s, hs, ?_, ?_⟩
  · rw [equalMeanSlab, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (continuous_equalMeanPath _).measurable hs]
    refine measure_mono_null ?_ (ae_iff.mp hσ)
    intro u hu ha
    change unitLoss true (equalMeanPath z u) =
      4 * (meanGap (equalMeanPath z u) / 2) ^ (1 + t.val) at hu
    rw [cost_path, meanGap_path, mul_div_cancel_left₀ _ two_ne_zero] at hu
    have he := (rpow_right_inj ha.1 ha.2.ne).mp (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) hu)
    exact h (Subtype.ext (add_left_cancel he))
  rw [equalMeanSlab, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_equalMeanPath _).measurable hs.compl]
  refine measure_mono_null (t := ∅) ?_ (measure_empty)
  intro u hu
  exfalso
  apply hu
  change unitLoss true (equalMeanPath t u) = 4 * (meanGap (equalMeanPath t u) / 2) ^ (1 + t.val)
  rw [cost_path, meanGap_path, mul_div_cancel_left₀ _ two_ne_zero]

theorem uniformWeight_interior :
    ∀ᵐ u ∂(uniformWeight : Measure unitInterval), u.val ∈ Ioo (0 : ℝ) 1 := by
  have h (a : unitInterval) : ∀ᵐ u ∂(volume : Measure unitInterval), u ≠ a := by
    simp [ae_iff]
  change ∀ᵐ u ∂(volume : Measure unitInterval), _
  filter_upwards [h 0, h 1] with u h₀ h₁
  exact ⟨u.property.1.lt_of_ne (fun e => h₀ (Subtype.ext e.symm)),
    u.property.2.lt_of_ne (fun e => h₁ (Subtype.ext e))⟩

def uniformDistance (S : Schedule) (p z t : unitInterval) (n : ℕ) :=
  (S.pooledFamily n).posteriorTV (equalMeanPrior p uniformWeight z : Measure Population)
    (equalMeanPrior p uniformWeight t : Measure Population)

variable (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1)
include hi hs hp

theorem uniform_merging_rate (h : z ≠ t) :
    ProbDist.QuantileScale (fun n => S.pooled n (point high))
      (uniformDistance S p z t) (fun n => (√(S.exposure n))⁻¹) := by
  have ht := slab_variation (hi.endpoint_scale hs) (by simp [meanGap, point_moment, high])
    (fun n => S.pooled_positive n _) hp hp (equalMeanSlab_volume uniformWeight_volume z)
    zero_lt_one (equalMeanSlab_volume uniformWeight_volume t) zero_lt_one
    (equalMeanSlab_singular h uniformWeight_interior)
  simp only [max_self, laplaceScale, sub_self, rpow_zero, mul_one, rpow_neg (sqrt_nonneg _),
    rpow_one] at ht
  exact ht

theorem uniform_merge_mean (z t : unitInterval) :
    Tendsto (fun n => (S.pooled n (point high)).expect (uniformDistance S p z t n))
      atTop (𝓝 0) :=
  (hi.endpoint_scale hs).variation_zero meanGap_positive (uniform_mass hp z).1
    (uniform_mass hp t).1

theorem uniform_merge_conflict (hz : 1 + z.val / 2 < δ) (ht : δ < 1 + t.val / 2)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (S.pooled n (point high)).chance (fun y =>
      uniformDistance S p z t n y < ε ∧ uniformAction S p t δ n y = true ∧
        uniformAction S p z δ n y = false)) atTop (𝓝 1) :=
  (hi.endpoint_scale hs).merge_on meanGap_positive (uniform_mass hp z).1
    (uniform_mass hp t).1 (uniform_conflict hi hs hp hz ht) hε

/-- Compare the predictive densities, both posteriors, and both actions on one record. -/
theorem uniform_evidence_conflict (hz : 1 + z.val / 2 < δ) (ht : δ < 1 + t.val / 2)
    {ε : ℝ} (hε : 0 < ε) :
    let Q := fun a n =>
      (S.pooledFamily n).average (equalMeanPrior p uniformWeight a : Measure Population)
    Tendsto (fun n => (S.pooled n (point high)).chance (fun y =>
      |Q z n y / Q t n y - 1| < ε ∧ uniformDistance S p z t n y < ε ∧
        uniformAction S p t δ n y = true ∧ uniformAction S p z δ n y = false))
      atTop (𝓝 1) := by
  have h := (hi.endpoint_scale hs).factor_and_merge_on meanGap_positive (uniform_mass hp z).1
    (uniform_mass hp t).1 (uniform_conflict hi hs hp hz ht) hε
  rw [equalMeanPrior_mass uniformWeight_volume zero_lt_one,
    equalMeanPrior_mass uniformWeight_volume zero_lt_one, div_self hp.1.ne'] at h
  exact h

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
