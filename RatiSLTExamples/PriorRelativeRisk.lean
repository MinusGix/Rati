/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EndpointPrediction

/-! # Holding the prediction prior fixed

Normalize each prior's integrated regret by the same no-data
benchmark used for worst risk. Its asymptotic ceiling is its
atom at the upper endpoint, unless the prior is concentrated there,
in which case the regret is identically zero.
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

def priorRelative (S : Schedule) (ρ : ProbabilityMeasure Population) (n : ℕ) (c : ℝ) :=
  (S.pooledFamily n).optimalRisk (ρ : Measure Population) (actionRegret (utility c)) / baseline c

def EveryPrior (S : Schedule) (C : ℕ → ℝ) : Prop :=
  ∀ ρ, Tendsto (fun n => priorRelative S ρ n (C n)) atTop (𝓝 0)

theorem prior_relative_eq (S : Schedule) (ρ : ProbabilityMeasure Population) (n : ℕ) (c : ℝ) :
    priorRelative S ρ n c =
    (S.pooledFamily n).optimalRisk (ρ : Measure Population) (prediction.regret c) / baseline c := by
  rw [priorRelative, PricedChoice.regret, prediction_reward]

theorem prior_relative_nonneg (S : Schedule) (ρ : ProbabilityMeasure Population)
    (n : ℕ) (hc : 0 < c) : 0 ≤ priorRelative S ρ n c :=
  div_nonneg ((S.pooledFamily n).optimalRisk_nonneg (bounded_regret (utility_continuous _)) _)
    (baseline_pos hc).le

theorem prior_relative_le (S : Schedule) (ρ : ProbabilityMeasure Population) (n : ℕ)
    (hc : 0 < c) : priorRelative S ρ n c ≤ relative S n c :=
  div_le_div_of_nonneg_right ((S.pooledFamily n).le_worstRisk
    (bounded_regret (utility_continuous c)) (ρ : Measure Population)) (baseline_pos hc).le

theorem prior_limit_iff (S : Schedule) (ρ : ProbabilityMeasure Population)
    (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => priorRelative S ρ n (C n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (S.pooledFamily n).optimalRisk (ρ : Measure Population)
        (prediction.regret (C n))) atTop (𝓝 0) := by
  simp_rw [prior_relative_eq]
  constructor
  · intro hh
    have ht := hh.mul (baseline_limit hc)
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ (baseline_pos hn).ne'
  intro hh
  simpa only [Pi.div_def, zero_div] using hh.div (baseline_limit hc) (by norm_num)

theorem no_endpoint_mass (S : Schedule) (hc : Tendsto C atTop atTop)
    (h : (ρ : Measure Population) {point high} = 0) :
    Tendsto (fun n => priorRelative S ρ n (C n)) atTop (𝓝 0) :=
  (prior_limit_iff S ρ hc).mpr (prediction.of_no_atom _ S.pooledFamily hc h)

theorem prior_ceiling (S : Schedule) (hc : Tendsto C atTop atTop)
    (hb : (ρ : Measure Population).real {point high} < b) :
    ∀ᶠ n in atTop, priorRelative S ρ n (C n) < b := by
  have hh := (prediction.safe_integral (ρ : Measure Population) hc).div
    (baseline_limit hc) (by norm_num)
  rw [prediction_stake, mul_div_cancel_right₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hb), hc.eventually (eventually_gt_atTop 0)]
    with n hn hp
  rw [prior_relative_eq]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (prediction.risk_le_safe _ _ _) (baseline_pos hp).le) hn

theorem prior_strict_ceiling (S : Schedule) (ρ : ProbabilityMeasure Population)
    (hc : Tendsto C atTop atTop) :
    ∃ b < (1 : ℝ), ∀ᶠ n in atTop, priorRelative S ρ n (C n) < b := by
  rcases (measureReal_le_one (μ := (ρ : Measure Population)) (s := {point high})).lt_or_eq
    with h | h
  · obtain ⟨b, hb, he⟩ := exists_between h
    exact ⟨b, he, prior_ceiling S hc hb⟩
  have ha : ∀ᵐ μ ∂(ρ : Measure Population), μ = point high := by
    rw [ae_iff]
    change (ρ : Measure Population) ({point high}ᶜ) = 0
    rw [← measureReal_eq_zero_iff, probReal_compl_eq_one_sub (measurableSet_singleton _),
      h, sub_self]
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
  rw [prior_relative_eq]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    ((S.pooledFamily n).optimalRisk_le (prediction.bounded _) (fun _ => true))
    (baseline_pos hn).le) ?_
  have he : (S.pooledFamily n).policyRisk (ρ : Measure Population) (prediction.regret (C n))
      (fun _ => true) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with μ hμ
    rw [ProbDist.expect_const, show μ = prediction.endpoint from hμ, prediction.endpoint_costly]
    rfl
  rw [he, zero_div]
  norm_num

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
