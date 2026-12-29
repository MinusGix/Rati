/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RandomPrice

/-! # Regret as a weighted testing problem

The endpoint contributes the cost of failing to use the
costly action there. The rest is controlled by its use
under the cost-weighted prior. The errors depend on
prices and the prior alone.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y]
    (P : LawFamily W Y) (π : Measure W) [IsProbabilityMeasure π]
    (d : Y → ProbDist Bool ℝ)

namespace PricedChoice
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] (D : PricedChoice W) (c u : ℝ)

def blindTail := (∫ w, D.regret c w false ∂π) - π.real {D.endpoint} * D.safe D.endpoint

def missedEndpoint := π.real {D.endpoint} * D.safe D.endpoint * (1 - P.uptake d D.endpoint)

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W]
    [IsProbabilityMeasure π] in
theorem missedEndpoint_nonneg : 0 ≤ D.missedEndpoint P π d :=
  mul_nonneg (mul_nonneg measureReal_nonneg D.safe_pos.le)
    (sub_nonneg.mpr (P.uptake_mem d _).2)

theorem missedEndpoint_le : D.missedEndpoint P π d ≤ D.ruleRisk P π d c := by
  have hh := integral_mono_measure (Measure.restrict_le_self (μ := π) (s := {D.endpoint}))
    (f := fun w => (P.law w).expect (fun y => mixedLoss (D.regret c) w (d y)))
    (.of_forall fun w => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((P.law w).nonneg y) ((D.bounded c).mixed.nonneg w (d y)))
    (P.actionLoss_integrable (D.bounded c).mixed d)
  rw [integral_singleton, smul_eq_mul, D.state_risk, D.endpoint_safe, D.zero] at hh
  unfold missedEndpoint
  exact le_trans (le_of_eq (by ring)) hh

theorem blindTail_nonneg : 0 ≤ D.blindTail π c := by
  have hi : Integrable (fun w => D.regret c w false) π := by
    obtain ⟨M, _, hu⟩ := ((D.bounded c).report false).bound
    exact (integrable_const M).mono' ((D.bounded c).report false).measurable.aestronglyMeasurable
      (.of_forall fun w => by simpa only [Real.norm_eq_abs] using hu w)
  have hh := integral_mono_measure (Measure.restrict_le_self (μ := π) (s := {D.endpoint}))
    (.of_forall fun w => (D.bounded c).nonneg w false) hi
  rw [integral_singleton, smul_eq_mul, D.endpoint_safe] at hh
  exact sub_nonneg.mpr hh

theorem rule_upper : D.ruleRisk P π d c ≤
    D.missedEndpoint P π d + c * D.weightedUse P π d + D.blindTail π c := by
  have hh := integral_mono_measure (Measure.restrict_le_self (μ := π) (s := {D.endpoint}))
    (.of_forall fun w => mul_nonneg (D.safe_nonneg w) (P.uptake_mem d w).1)
    (P.uptake_integrable π d _ (.of_continuous D.safe_continuous))
  rw [integral_singleton, smul_eq_mul] at hh
  unfold missedEndpoint blindTail
  linarith only [hh, D.risk_balance P π d c]

theorem rule_lower :
    D.missedEndpoint P π d + (c - u) * D.weightedUse P π d ≤
      D.ruleRisk P π d c + D.blindTail π u := by
  have hh := D.blindTail_nonneg π c
  unfold blindTail at *
  linarith only [D.risk_balance P π d c, D.risk_balance P π d u,
    D.missedEndpoint_le P π d u, hh]

theorem blindTail_limit {C : ℕ → ℝ} (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => D.blindTail π (C n)) atTop (𝓝 0) :=
  by simpa only [blindTail, sub_self] using
    (D.safe_integral π hc).sub_const (π.real {D.endpoint} * D.safe D.endpoint)

theorem weightedUse_bound :
    c * D.weightedUse P π d ≤
      2 * (D.ruleRisk P π d c + D.blindTail π (c / 2)) := by
  linarith only [D.rule_lower P π d c (c / 2),
    D.missedEndpoint_nonneg P π d]

end PricedChoice

end Rati.SLT.LawFamily
