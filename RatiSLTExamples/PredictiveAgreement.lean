/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionAgreement
import RatiSLTExamples.PriceInstability

/-! # What still transfers between priors

With the same positive endpoint mass and vanishing Bayes risks,
the evidence, posteriors and Bayes actions agree asymptotically
at the endpoint. Under either predictive law, mutual absolute
continuity suffices for the two actions to agree in probability.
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
variable {f : ℕ → ℕ} {h : unitInterval}
variable {σ τ : ProbabilityMeasure Population}

def predictionError (S : Schedule) (ρ : ProbabilityMeasure Population) (C : ℕ → ℝ)
    (d : Predictor S) (n : ℕ) :=
  prediction.errorProb (S.pooledFamily n) (ρ : Measure Population) (d n) (C n)

def disagreement (S : Schedule) (ρ σ : ProbabilityMeasure Population)
    (C : ℕ → ℝ) (τ : ProbabilityMeasure Population) (n : ℕ) :=
  ((S.pooledFamily n).average (τ : Measure Population)).chance (fun y =>
    bayesSign S ρ C n y ≠ bayesSign S σ C n y)

def jointAgreement (S : Schedule) (ρ σ : ProbabilityMeasure Population)
    (C : ℕ → ℝ) (ε : ℝ) (n : ℕ) :=
  let P := S.pooledFamily n
  (P.law (point high)).chance (fun y =>
    |P.average (ρ : Measure Population) y / P.average (σ : Measure Population) y - 1| < ε ∧
    P.posteriorTV (ρ : Measure Population) (σ : Measure Population) y < ε ∧
    bayesSign S ρ C n y = true ∧ bayesSign S σ C n y = true)

theorem prediction_error_transfer (hac : (σ : Measure Population) ≪ (ρ : Measure Population))
    (hc : Tendsto C atTop atTop) {d : Predictor S}
    (hr : Tendsto (predictionRisk S ρ C d) atTop (𝓝 0)) :
    Tendsto (predictionError S σ C d) atTop (𝓝 0) :=
  prediction.transfer_error (P := S.pooledFamily) hac hc (d := d) hr

theorem BayesLearns.agreement (hρ : BayesLearns S ρ C) (hσ : BayesLearns S σ C)
    (hc : Tendsto C atTop atTop) (h₁ : (τ : Measure Population) ≪ (ρ : Measure Population))
    (h₂ : (τ : Measure Population) ≪ (σ : Measure Population)) :
    Tendsto (disagreement S ρ σ C τ) atTop (𝓝 0) :=
  prediction.transfer_agreement (P := S.pooledFamily)
    (f := bayesSign S ρ C) (g := bayesSign S σ C) h₁ h₂ hc hρ hσ

theorem BayesLearns.joint (hρ : BayesLearns S ρ C) (hσ : BayesLearns S σ C)
    (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < (ρ : Measure Population).real {point high})
    (hm : (ρ : Measure Population).real {point high} = (σ : Measure Population).real {point high})
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (jointAgreement S ρ σ C ε) atTop (𝓝 1) := by
  have hq := hp.trans_eq hm
  have ha := prediction.both_uptake (P := S.pooledFamily)
    (f := bayesSign S ρ C) (g := bayesSign S σ C)
    (reliable_of_learning (d₀ := bayesPredictor S ρ C) hp hρ)
    (reliable_of_learning (d₀ := bayesPredictor S σ C) hq hσ)
  have h := (hi.endpoint_scale hs).factor_and_merge_on meanGap_positive hp hq ha hε
  rw [hm, div_self hq.ne'] at h
  exact h

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
