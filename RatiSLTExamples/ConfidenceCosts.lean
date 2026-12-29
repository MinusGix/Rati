/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceRegret
import RatiSLTExamples.ConfidentPrediction

/-! # Same exposure and price, different costs of confidence

With no miss constraint both equal-mean priors can learn.
With a common constraint one still learns while every feasible
rule has divergent regret at the other prior.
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

theorem confident_power_diverges (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : p.val < 1) (hk : κ ∈ Ioo (0 : ℝ) 1)
    (hδ : (1 - κ) * (1 + z.val / 2) < δ) {d : Predictor S}
    (hd : Confident S.pooledFamily (point high) (fun n => S.exposure n ^ κ) d) :
    Tendsto (uniformRisk S p z δ d) atTop atTop := by
  have ha := sub_pos.mpr hk.2
  have hr := ((tendsto_rpow_atTop ha).comp hs.exposure).congr' (effective_power hs κ).symm
  have he := sign_confidence hi ((tendsto_rpow_atTop hk.1).comp hs.exposure) hr
  have hd' : 0 < δ := lt_trans (by have := z.property.1; positivity) hδ
  refine prediction.confidence_diverges he (uniform_volume hp z)
    ((tendsto_rpow_atTop hd').comp hs.exposure) hd ?_
  exact ((tendsto_rpow_atTop (sub_pos.mpr hδ)).comp hs.exposure).congr'
    (confidence_priced_power hs z δ κ).symm

theorem confidence_separation (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : p.val ∈ Ioo (0 : ℝ) 1) (hk : κ ∈ Ioo (0 : ℝ) 1)
    (hδ : 1 - κ < δ) (h₁ : δ < 1) (h₂ : δ < (1 - κ) * (3 / 2)) :
    let C := fun n => S.exposure n ^ δ
    let U := fun n => S.exposure n ^ κ
    let ρ := equalMeanPrior p uniformWeight
    (∀ t, Tendsto (fun n => (S.pooledFamily n).optimalRisk
      (ρ t : Measure Population) (prediction.regret (C n))) atTop (𝓝 0)) ∧
    ConfidentLearning S (ρ 1) C U ∧
    ∀ d : Predictor S, Confident S.pooledFamily (point high) U d →
      Tendsto (predictionRisk S (ρ 0) C d) atTop atTop := by
  have h₀ := (sub_pos.mpr hk.2).trans hδ
  refine ⟨fun t => uniform_optimal_zero hi hs hp h₀ (t := t) ?_,
    (confidence_power_iff hi hs hp.2 1 h₀ hk.1).mpr ?_,
    fun _ hd => confident_power_diverges hi hs hp.2 hk (z := 0) ?_ hd⟩
  · linarith only [h₁, t.property.1]
  · change δ < (1 - κ) * (1 + (1 : ℝ) / 2)
    linarith only [h₂]
  simpa using hδ


theorem affordable_power_iff (hs : Pooled S 1) (hδ : 0 < δ) (κ : ℝ) :
    Affordable S (fun n => S.exposure n ^ δ) (fun n => S.exposure n ^ κ) ↔
      δ ≤ (1 - κ) / 2 := by
  let F := fun n => S.exposure n ^ δ /
    confidencePrecision S (fun i => S.exposure i ^ κ) n
  have he : F =ᶠ[atTop] (fun n => S.exposure n ^ (δ - (1 - κ) / 2)) := by
    filter_upwards [effective_power hs κ, hs.exposure.eventually (eventually_gt_atTop 0)]
      with n hh hn
    unfold F
    rw [confidencePrecision, hh, sqrt_eq_rpow, ← rpow_mul hn.le,
      ← div_eq_mul_one_div (1 - κ), rpow_sub hn]
  constructor
  · rintro ⟨_, b, hb⟩
    by_contra! h
    have ht : Tendsto F atTop atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr h)).comp hs.exposure).congr' he.symm
    change ∀ᶠ n in atTop, F n ≤ b at hb
    obtain ⟨n, hn, hh⟩ := (hb.and (ht.eventually (eventually_gt_atTop b))).exists
    exact hh.not_ge hn
  intro h
  have ha : 0 < 1 - κ := by linarith only [hδ, h]
  refine ⟨((tendsto_rpow_atTop ha).comp hs.exposure).congr' (effective_power hs κ).symm,
    1, ?_⟩
  change ∀ᶠ n in atTop, F n ≤ 1
  filter_upwards [he, hs.exposure.eventually (eventually_ge_atTop 1)] with n hn ht
  rw [hn]
  exact rpow_le_one_of_one_le_of_nonpos ht (sub_nonpos.mpr h)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
