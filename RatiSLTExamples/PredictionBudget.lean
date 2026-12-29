/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RiskBudget
import RatiSLT.EndpointContiguity
import RatiSLTExamples.EqualMeanPrices

/-! # One prediction rule evaluated at two priors

Take the same law of the mean and the same endpoint mass.
The power of exposure needed to protect a second prior depends
on how it distributes the displacement among individuals.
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

abbrev Predictor (S : Schedule) := ∀ n, S.Retained n → ProbDist Bool ℝ

/-- Unnormalized regret, relative to the best sign at the true population. -/
def predictionRisk (S : Schedule) (ρ : ProbabilityMeasure Population) (C : ℕ → ℝ)
    (f : Predictor S) (n : ℕ) :=
  prediction.ruleRisk (S.pooledFamily n) (ρ : Measure Population) (f n) (C n)

def uniformRisk (S : Schedule) (p z : unitInterval) (δ : ℝ) (f : Predictor S) :=
  predictionRisk S (equalMeanPrior p uniformWeight z) (fun n => S.exposure n ^ δ) f

theorem priced_power (hs : Pooled S 1) (δ : ℝ) (z : unitInterval) :
    (fun n => S.exposure n ^ δ * weightedScale S (2 + z.val) 1 n) =ᶠ[atTop]
      (fun n => S.exposure n ^ (δ - (1 + z.val / 2))) := by
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0)] with n hn
  rw [weightedScale_power, show (2 + z.val) / 2 = 1 + z.val / 2 by ring,
    rpow_sub hn, div_eq_mul_inv (S.exposure n ^ δ)]

variable (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1)
include hi hs hp

theorem uniform_optimal_zero (hδ : 0 < δ) (ht : δ < 1 + t.val / 2) :
    Tendsto (fun n => (S.pooledFamily n).optimalRisk
      (equalMeanPrior p uniformWeight t : Measure Population)
      (prediction.regret (S.exposure n ^ δ))) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => S.exposure n ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hs.exposure
  have h₀ := t.property.1
  rw [prediction.weighted_learning (hi.endpoint_scale hs) (uniform_mass hp t).1
    (uniform_volume hp.2 t) (by positivity) hc]
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp hs.exposure).congr' ?_
  rw [neg_sub]
  exact (priced_power hs δ t).symm

/-- The contamination and shift parameters can each be anywhere in the unit interval. -/
theorem uniform_budget_iff (hδ : 0 < δ) (ht : δ < 1 + t.val / 2) (z : unitInterval)
    (hb : 0 < b) (hB : ∀ᶠ n in atTop, b ≤ B n) :
    (∃ f : Predictor S, Tendsto (uniformRisk S p t δ f) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, uniformRisk S p z δ f n ≤ B n) ↔
    Tendsto (fun n => S.exposure n ^ (δ - (1 + z.val / 2)) / B n) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => S.exposure n ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hs.exposure
  have hz := z.property.1
  unfold uniformRisk predictionRisk
  rw [prediction.risk_budget_iff (hi.endpoint_scale hs) (hi.endpoint_contiguous hs)
    (uniform_mass hp z).1 (uniform_mass hp t).1 (uniform_volume hp.2 z) (by positivity) hc hb hB,
    and_iff_right (uniform_optimal_zero hi hs hp hδ ht)]
  exact tendsto_congr' ((priced_power hs δ z).div (EventuallyEq.refl _ _))

theorem uniform_penalty (hz : 1 + z.val / 2 ≤ δ) {f : Predictor S}
    (hf : Tendsto (uniformRisk S p t δ f) atTop (𝓝 0)) :
    Tendsto (fun n => uniformRisk S p z δ f n /
      S.exposure n ^ (δ - (1 + z.val / 2))) atTop atTop := by
  have ha := z.property.1
  have hc : Tendsto (fun n => S.exposure n ^ δ) atTop atTop :=
    (tendsto_rpow_atTop (lt_of_lt_of_le (by positivity) hz)).comp hs.exposure
  have he := hi.endpoint_scale hs
  have hh := prediction.uptake_of_learning S.pooledFamily _ f (uniform_mass hp t).1 hf
  have hs' : ∀ᶠ n in atTop,
      1 ≤ S.exposure n ^ δ * weightedScale S (2 + z.val) 1 n := by
    filter_upwards [hs.exposure.eventually (eventually_ge_atTop 1), priced_power hs δ z]
      with n hn he'
    rw [he']
    exact one_le_rpow hn (sub_nonneg.mpr hz)
  refine (prediction.risk_over_scale he.grows he.measurable (hi.endpoint_contiguous hs)
    (uniform_volume hp.2 z) (by positivity) hc hh zero_lt_one hs').congr' ?_
  exact (EventuallyEq.refl _ _).div (priced_power hs δ z)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
