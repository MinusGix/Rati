/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceBoundary
import RatiSLTExamples.ConfidenceThresholds
import RatiSLTExamples.PredictionThresholds

/-! # Confident prediction with or without knowing the prior

For growing confidence the boundary is inclusive for both
quantifier orders. Beyond the boundary a single prior defeats
all rules meeting the endpoint constraint.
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

/-- The price can grow as fast as the inverse confidence radius. -/
def Affordable (S : Schedule) (C U : ℕ → ℝ) :=
  Tendsto (fun n => S.exposure n / U n) atTop atTop ∧
    IsBoundedUnder (· ≤ ·) atTop (fun n => C n / confidencePrecision S U n)

variable (hi : BoundedInfo S) (hc : Tendsto C atTop atTop) (hu : Tendsto U atTop atTop)
include hi hc hu

theorem prediction_counterprior (hs : ¬ Affordable S C U) (hp : a ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ : ProbabilityMeasure Population, (ρ : Measure Population).real {point high} = a ∧
      ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ d : Predictor S,
        Confident S.pooledFamily (point high) U d →
          Tendsto (predictionRisk S ρ C d ∘ u) atTop atTop := by
  by_cases hr : Tendsto (fun n => S.exposure n / U n) atTop atTop
  · have hh := prediction.confidence_counterprior (s := a) (sign_confidence hi hu hr)
      prediction_power_floor hc
    simp only [rpow_one] at hh
    exact hh (fun h => hs ⟨hr, h⟩) hp
  rw [tendsto_atTop] at hr
  push Not at hr
  obtain ⟨t, ht⟩ := hr
  obtain ⟨c, h₁, h₂⟩ := hi.fixed_radius hu t
  obtain ⟨b, hb, hh⟩ := prediction_power_floor
  obtain ⟨s, ⟨w, hw, hw'⟩, h₃, h₄⟩ := (hh.and (show ∀ᶠ s in 𝓝[>] (0 : ℝ),
    0 < s ∧ s < c⁻¹ from Ioo_mem_nhdsGT (inv_pos.mpr h₁))).exists
  have hw₀ : 0 < prediction.costly w := lt_of_lt_of_le (by positivity) hw'
  refine prediction.expense_obstruction_for hc (P := S.pooledFamily)
    (fun n q => 1 - (S.pooledFamily n).uptake q (point high) ≤ exp (-U n)) ?_ hp
  intro M hM j
  have hg := (hc.atTop_mul_const hw₀).eventually (eventually_gt_atTop (2 * M))
  obtain ⟨n, hn, he, hm, hj⟩ := (ht.and_eventually
    (h₂.and (hg.and (eventually_ge_atTop j)))).exists
  refine ⟨n, hj, w, fun e => hw₀.ne' ((prediction.zero_iff _).mpr e), fun d hd => ?_⟩
  have h₅ := he hn.le d hd w (hw.trans h₄.le)
  have h₆ : 0 < C n * prediction.costly w := lt_trans (by positivity) hm
  rw [PricedChoice.expense, ← mul_assoc]
  exact lt_of_lt_of_le (by linarith only [hm]) (mul_le_mul_of_nonneg_left h₅ h₆.le)

theorem confident_individual :
    (∀ ρ, ConfidentLearning S ρ C U) ↔ Affordable S C U := by
  constructor
  · intro h
    by_contra hs
    obtain ⟨ρ, _, u, hm, ht⟩ := prediction_counterprior hi hc hu hs
      (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
    obtain ⟨d, hd, hd'⟩ := h ρ
    exact not_tendsto_nhds_of_tendsto_atTop (ht d hd) 0 (hd'.comp hm.tendsto_atTop)
  rintro ⟨hr, hb⟩
  have h := prediction.confident_individual_iff (sign_confidence hi hu hr)
    prediction_power_floor hc one_pos two_pos prediction_power_bound
  simp only [rpow_one] at h
  exact h.mpr hb

theorem confident_common :
    (∃ f : ∀ n, S.Retained n → Bool,
      Confident S.pooledFamily (point high) U (fun n y => ProbDist.dirac (f n y)) ∧
      ∀ ρ, Tendsto (predictionRisk S ρ C (fun n y => ProbDist.dirac (f n y))) atTop (𝓝 0)) ↔
      Affordable S C U := by
  constructor
  · rintro ⟨_, he, hh⟩
    exact (confident_individual hi hc hu).mp fun ρ => ⟨_, he, hh ρ⟩
  rintro ⟨hr, hb⟩
  have h := prediction.confident_common_iff (sign_confidence hi hu hr)
    prediction_power_floor hc one_pos two_pos prediction_power_bound
  simp only [rpow_one] at h
  exact h.mpr hb

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
