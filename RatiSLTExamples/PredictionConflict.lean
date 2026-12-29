/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorConflict
import RatiSLTExamples.PredictionBudget

/-! # Opposite predictions on the same histories

The two priors have the same distribution of the population
mean. Their decisions are compared under the common event
of a pure upper population, which has positive probability
under both.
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

def uniformAction (S : Schedule) (p z : unitInterval) (δ : ℝ) (n : ℕ) :=
  (S.pooledFamily n).posteriorAction (equalMeanPrior p uniformWeight z : Measure Population)
    (prediction.regret (S.exposure n ^ δ))

theorem priced_power_large (hs : Pooled S 1) (hz : 1 + z.val / 2 < δ) :
    Tendsto (fun n => S.exposure n ^ δ * weightedScale S (2 + z.val) 1 n) atTop atTop :=
  ((tendsto_rpow_atTop (sub_pos.mpr hz)).comp hs.exposure).congr' (priced_power hs δ z).symm

variable (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1)
    (hz : 1 + z.val / 2 < δ)
include hi hs hp hz

theorem bounded_risk_floor {f : Predictor S}
    (hf : ∀ᶠ n in atTop, uniformRisk S p z δ f n ≤ b)
    (t : unitInterval) (ha : a < 4 * p.val) :
    ∀ᶠ n in atTop, a < uniformRisk S p t δ f n := by
  have h₀ := z.property.1
  have hc : Tendsto (fun n => S.exposure n ^ δ) atTop atTop :=
    (tendsto_rpow_atTop (lt_trans (by positivity) hz)).comp hs.exposure
  have hh := prediction.abstain_of_bounded (hi.endpoint_scale hs) (uniform_volume hp.2 z)
    hc (priced_power_large hs hz) (d := f) hf
  refine prediction.regret_of_abstention (equalMeanPrior p uniformWeight t : Measure Population)
    hh ?_
  rw [prediction_stake, mul_comm]
  change a < 4 * (equalMeanPrior p uniformWeight t : Measure Population).real {point high}
  rwa [equalMeanPrior_mass uniformWeight_volume zero_lt_one]

theorem uniform_conflict (ht : δ < 1 + t.val / 2) :
    Tendsto (fun n => (S.pooled n (point high)).chance (fun y =>
      uniformAction S p t δ n y = true ∧ uniformAction S p z δ n y = false)) atTop (𝓝 1) := by
  have h₀ := z.property.1
  have hδ : 0 < δ := lt_trans (by positivity) hz
  have hc : Tendsto (fun n => S.exposure n ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hs.exposure
  exact prediction.posterior_conflict (hi.endpoint_scale hs) (uniform_volume hp.2 z)
    hc (priced_power_large hs hz) (uniform_mass hp t).1 (uniform_optimal_zero hi hs hp hδ ht)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
