/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceObstruction
import RatiSLTExamples.PredictionConfidence

/-! # How fast can confidence grow with exposure?

The price can diverge arbitrarily slowly. Even then, the
logarithm of inverse miss probability must grow strictly
slower than exposure. Below that boundary the weighted
volume gives an exact test.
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
variable {l q κ : ℝ}

theorem ConfidentLearning.exposure (h : ConfidentLearning S ρ C U)
    (hi : BoundedInfo S) (hv : PredictionVolume ρ l q)
    (hc : Tendsto C atTop atTop) (hu : Tendsto U atTop atTop) :
    Tendsto (fun n => S.exposure n / U n) atTop atTop := by
  obtain ⟨d, hd, hr⟩ := h
  let _ : IsFiniteMeasure (weightedPrior (ρ : Measure Population) prediction.costly) :=
    (BoundedReport.of_continuous prediction.costly_continuous).finite_weight
  have ht := prediction.weightedUse_of_learning S.pooledFamily (ρ : Measure Population)
    d hc hr
  refine hi.confidence_requires_exposure hu (ν := weightedPrior (ρ : Measure Population)
    prediction.costly) hv hd ?_
  refine (ht.div_atTop hc).congr' ?_
  filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'

theorem confidence_threshold (hi : BoundedInfo S) (hv : PredictionVolume ρ l q)
    (hc : Tendsto C atTop atTop) (hu : Tendsto U atTop atTop) :
    ConfidentLearning S ρ C U ↔
      Tendsto (fun n => S.exposure n / U n) atTop atTop ∧
      Tendsto (fun n => C n * laplaceScale l q (confidencePrecision S U n)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hr := h.exposure hi hv hc hu
    exact ⟨hr, (confidence_volume_iff hi hv hc hu hr).mp h⟩
  rintro ⟨hr, ht⟩
  exact (confidence_volume_iff hi hv hc hu hr).mpr ht

theorem power_ratio_zero (h : Tendsto B atTop atTop) (a b : ℝ) :
    Tendsto (fun n => B n ^ (a - b)) atTop (𝓝 0) ↔ a < b := by
  constructor
  · intro ht
    obtain ⟨n, hn, hh⟩ := ((h.eventually (eventually_ge_atTop 1)).and
      (ht.eventually (gt_mem_nhds zero_lt_one))).exists
    exact lt_of_not_ge (fun hab => hh.not_ge (one_le_rpow hn (sub_nonneg.mpr hab)))
  intro hab
  rw [← neg_sub b a]
  exact (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp h

theorem effective_power (hs : Pooled S 1) (κ : ℝ) :
    (fun n => S.exposure n / S.exposure n ^ κ) =ᶠ[atTop]
      (fun n => S.exposure n ^ (1 - κ)) := by
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0)] with n hn
  rw [rpow_sub hn, rpow_one]

theorem confidence_priced_power (hs : Pooled S 1) (z : unitInterval) (δ κ : ℝ) :
    (fun n => S.exposure n ^ δ * laplaceScale (2 + z.val) 1
      (confidencePrecision S (fun i => S.exposure i ^ κ) n)) =ᶠ[atTop]
      (fun n => S.exposure n ^ (δ - (1 - κ) * (1 + z.val / 2))) := by
  filter_upwards [effective_power hs κ, hs.exposure.eventually (eventually_gt_atTop 0)]
    with n he hn
  rw [confidence_precision_power (by positivity), ← div_eq_mul_inv,
    he, ← rpow_mul hn.le, rpow_sub hn]

theorem confidence_power_iff (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : p.val < 1) (z : unitInterval) (hδ : 0 < δ) (hk : 0 < κ) :
    ConfidentLearning S (equalMeanPrior p uniformWeight z)
      (fun n => S.exposure n ^ δ) (fun n => S.exposure n ^ κ) ↔
      δ < (1 - κ) * (1 + z.val / 2) := by
  have hc := (tendsto_rpow_atTop hδ).comp hs.exposure
  have hu := (tendsto_rpow_atTop hk).comp hs.exposure
  simp only [Function.comp_def] at hc hu
  rw [confidence_threshold hi (uniform_volume hp z) hc hu,
    tendsto_congr' (confidence_priced_power hs z δ κ), power_ratio_zero hs.exposure]
  refine and_iff_right_of_imp fun h => ?_
  have ha : 0 < 1 - κ := pos_of_mul_pos_left (hδ.trans h) (by have := z.property.1; positivity)
  exact ((tendsto_rpow_atTop ha).comp hs.exposure).congr' (effective_power hs κ).symm

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
