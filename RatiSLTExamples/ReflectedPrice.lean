/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RiskTransport
import RatiSLTExamples.UniformPrices

/-! # Exact symmetry under exchanging cheap and expensive actions

Flip every recorded sign and reflect the latent population.
The same factor rescales regret with or without observations.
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
open Asymptotics Panels Real Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}

def flipHistory (S : Schedule) (n : ℕ) : S.Retained n ≃ S.Retained n :=
  Equiv.piCongrRight fun i => Equiv.piCongrRight fun _ => flipRow (S.m i)

theorem reflected_history (S : Schedule) (n : ℕ) (μ : Population) (y : S.Retained n) :
    S.pooled n (mirrorPopulation μ) (flipHistory S n y) = S.pooled n μ y := by
  simp only [Schedule.pooled, accumulated, ProbDist.pi_apply, Schedule.experiments,
    ProbDist.iid_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Finset.prod_congr rfl fun j _ => mirror_record _ _ μ (y i j)

theorem reflected_gap (hc : 0 < c) (μ : Population) :
    gap c μ = -(c * gap c⁻¹ (mirrorPopulation μ)) := by
  rw [gap_eq, gap_eq, mirror_moment, mirror_moment]
  norm_num
  field_simp
  ring

theorem reflected_regret (hc : 0 < c) (μ : Population) (b : Bool) :
    actionRegret (utility c) μ (!b) = c * actionRegret (utility c⁻¹) (mirrorPopulation μ) b := by
  simp only [binary_regret_eq,
    show ∀ d, payoffGap (utility d) true false = gap d from fun _ => rfl]
  cases b <;> simp [reflected_gap hc μ, mul_max_of_nonneg _ _ hc.le, max_comm]

theorem reflected_risk_le (S : Schedule) (n : ℕ) (hc : 0 < c) :
    risk S n c ≤ c * risk S n c⁻¹ := by
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  exact worstRisk_transport (bounded_regret (utility_continuous _))
    (bounded_regret (utility_continuous _)) hc.le
    (show Measurable mirrorPopulation from
      (ProbabilityMeasure.continuous_map continuous_reflectSignal).measurable)
    (flipHistory S n) Bool.not (reflected_history S n) fun μ b => (reflected_regret hc μ b).le

theorem reflected_risk (S : Schedule) (n : ℕ) (hc : 0 < c) :
    risk S n c = c * risk S n c⁻¹ := by
  apply le_antisymm (reflected_risk_le S n hc)
  have hh := reflected_risk_le S n (inv_pos.mpr hc)
  rwa [inv_inv, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm _ c] at hh

theorem reflected_relative (S : Schedule) (n : ℕ) (hc : 0 < c) :
    relative S n c = relative S n c⁻¹ := by
  have he : baseline c = c * baseline c⁻¹ := by
    rw [← baseline_zero S hc, ← baseline_zero S (inv_pos.mpr hc)]
    exact reflected_risk S 0 hc
  rw [relative, relative, reflected_risk S n hc, he, mul_div_mul_left _ _ hc.ne']

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
