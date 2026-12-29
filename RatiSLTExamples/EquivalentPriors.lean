/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CountableAdaptation
import RatiSLTExamples.PredictiveAgreement

/-! # Close equivalent priors with catastrophic decision transfer

The reference prior is fixed before choosing the perturbation
size and the list of predictors. An arbitrarily small, fixed
reweighting preserves learnability, the mean law, all null
sets and asymptotic action agreement. Nevertheless, expected
regret can grow without bound on one common subsequence.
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
variable {ε : ℝ}

/-- Constraints on the two fixed priors, independent of any decision rule. -/
structure PriorMatch (ρ σ : ProbabilityMeasure Population) (p : unitInterval)
    (ε : ℝ) : Prop where
  left_mass : (ρ : Measure Population).real {point high} = p.val
  right_mass : (σ : Measure Population).real {point high} = p.val
  mean_law : (σ : Measure Population).map (moment 1) = (ρ : Measure Population).map (moment 1)
  right_ac : (σ : Measure Population) ≪ (ρ : Measure Population)
  left_ac : (ρ : Measure Population) ≪ (σ : Measure Population)
  events : ∀ s, |(σ : Measure Population).real s - (ρ : Measure Population).real s| < ε
  histories : ∀ (S : Schedule) (n : ℕ),
    tvDist ((S.pooledFamily n).average (σ : Measure Population))
      ((S.pooledFamily n).average (ρ : Measure Population)) < ε

theorem nearby_match (p z : unitInterval) (f : ℕ → ℕ) (hh : h.val < 1) (he : h.val < ε) :
    PriorMatch (referencePrior p z) (nearbyPrior p z f h) p ε := by
  obtain ⟨hr, hl⟩ := reweighted_ac (components p z) f h hh
  exact ⟨reference_mass p z, nearby_mass p z f h, nearby_mean p z f h, hr, hl,
    fun s => (reweighted_close _ _ _ s).trans_lt he,
    fun S n => (reweighted_predictive _ _ _ (S.pooledFamily n)).trans_lt he⟩

/-- The error probability counts ties, and the regret has no price normalization. -/
structure TransferFailure (S : Schedule) (ρ σ : ProbabilityMeasure Population)
    (C : ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  left_learns : BayesLearns S ρ C
  right_learns : BayesLearns S σ C
  endpoint : ∀ δ > 0, Tendsto (jointAgreement S ρ σ C δ) atTop (𝓝 1)
  left_agree : Tendsto (disagreement S ρ σ C ρ) atTop (𝓝 0)
  right_agree : Tendsto (disagreement S ρ σ C σ) atTop (𝓝 0)
  rare : Tendsto (predictionError S σ C (bayesPredictor S ρ C)) atTop (𝓝 0)
  expensive : Tendsto (predictionRisk S σ C (bayesPredictor S ρ C) ∘ u) atTop atTop

variable (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1)
    (hz : z.val < 1)
include hi hs hp hz

theorem equivalent_prior_failure (hε : 0 < ε) (q : ℕ → Predictor S) :
    let ρ := referencePrior p z
    let C := criticalPrice S z
    ∃ (σ : ProbabilityMeasure Population) (u : ℕ → ℕ),
      PriorMatch ρ σ p ε ∧ StrictMono u ∧ TransferFailure S ρ σ C u ∧
      ∀ j, (¬ Tendsto (predictionRisk S σ C (q j)) atTop (𝓝 0)) ∧
        (Tendsto (predictionRisk S ρ C (q j)) atTop (𝓝 0) →
          Tendsto (predictionError S σ C (q j)) atTop (𝓝 0) ∧
          Tendsto (predictionRisk S σ C (q j) ∘ u) atTop atTop) := by
  intro ρ C
  obtain ⟨a, ha, he⟩ := exists_between (lt_min hε one_pos)
  let h : unitInterval := ⟨a, ha.le, (lt_min_iff.mp he).2.le⟩
  let r : ℕ → Predictor S
    | 0 => bayesPredictor S ρ C
    | j + 1 => q j
  obtain ⟨f, u, hu, hr⟩ := menu_explosion hi hs hp z (h := h) ha r
  let σ := nearbyPrior p z f h
  have hm : PriorMatch ρ σ p ε :=
    nearby_match p z f (h := h) (lt_min_iff.mp he).2 (lt_min_iff.mp he).1
  have hl : BayesLearns S ρ C := reference_learns hs hp.2 hz hi
  have ht : BayesLearns S σ C := nearby_learns hs hp.2 hz hi f h
  have hc : Tendsto C atTop atTop := criticalPrice_tendsto hs z
  have hx : 0 < (ρ : Measure Population).real {point high} := by
    rw [hm.left_mass]
    exact hp.1
  refine ⟨σ, u, hm, hu, ⟨hl, ht, hl.joint ht hi hs hx (hm.left_mass.trans hm.right_mass.symm),
    hl.agreement ht hc .rfl hm.left_ac, hl.agreement ht hc hm.right_ac .rfl,
    prediction_error_transfer hm.right_ac hc hl,
    (hr 0).1 (reliable_of_learning hx hl)⟩, fun j => ⟨(hr (j + 1)).2, fun hj => ?_⟩⟩
  exact ⟨prediction_error_transfer hm.right_ac hc hj,
    (hr (j + 1)).1 (reliable_of_learning hx hj)⟩

/-- Even with different reweightings, a countable list shares a deterministic learner. -/
theorem countable_nearby (F : ℕ → ℕ → ℕ) (H : ℕ → unitInterval) :
    ∃ d : ∀ n, S.Retained n → Bool, ∀ j,
      Tendsto (predictionRisk S (nearbyPrior p z (F j) (H j)) (criticalPrice S z)
        (fun n y => ProbDist.dirac (d n y))) atTop (𝓝 0) := by
  refine prediction.countable_targets S.pooledFamily (fun j => nearbyPrior p z (F j) (H j))
    (fun _ => criticalPrice S z) ?_ (fun _ => criticalPrice_tendsto hs z) ?_
  · intro j
    change 0 < (nearbyPrior p z (F j) (H j) : Measure Population).real {point high}
    rw [nearby_mass]
    exact hp.1
  intro j
  exact ⟨bayesPredictor S _ _, nearby_learns hs hp.2 hz hi (F j) (H j)⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
