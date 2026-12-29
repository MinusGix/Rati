/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RuleLearning

/-! # Screening expensive decisions with another prior

Retain the original randomized rule whenever the priced
posterior cost under the screening prior fits the budget.
Use the safe action otherwise. The screening prior controls
the bill even if the initial rule ignored it entirely.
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
    [MeasurableSingletonClass W] (D : PricedChoice W) (c t : ℝ)

def screened (y : Y) :=
  if c * P.posterior π D.costly y ≤ t then d y else ProbDist.dirac false

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W]
    [IsProbabilityMeasure π] in
theorem screened_uptake (w : W) :
    P.uptake (D.screened P π d c t) w ≤ P.uptake d w := by
  apply ProbDist.expect_mono
  intro y
  unfold screened
  split
  · exact le_rfl
  exact (d y).nonneg true

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W]
    [IsProbabilityMeasure π] in
theorem screened_retains (w : W) :
    P.uptake d w - (P.law w).chance (fun y => t ≤ c * P.posterior π D.costly y) ≤
      P.uptake (D.screened P π d c t) w := by
  rw [uptake, ProbDist.chance, ← ProbDist.expect_sub]
  apply ProbDist.expect_mono
  intro y
  split
  · exact (sub_nonpos.mpr ((d y).le_one true)).trans
      ((D.screened P π d c t y).nonneg true)
  rename_i h
  rw [sub_zero, screened, ite_eq_left (le_of_not_ge h)]

omit [MeasurableSingletonClass W] [IsProbabilityMeasure π] in
theorem screened_mono (ν : Measure W) [IsProbabilityMeasure ν] :
    D.weightedUse P ν (D.screened P π d c t) ≤ D.weightedUse P ν d := by
  let _ := (BoundedReport.of_continuous D.costly_continuous).finite_weight (π := ν)
  apply integral_mono (P.integrable_law_expect _ (fun y => D.screened P π d c t y true))
    (P.integrable_law_expect _ (fun y => d y true)) (D.screened_uptake P π d c t)

omit [MeasurableSingletonClass W] in
theorem screened_cap (ht : 0 ≤ t) :
    c * D.weightedUse P π (D.screened P π d c t) ≤ t := by
  have he := P.weighted_prediction (π := π) (.of_continuous D.costly_continuous)
    D.costly_nonneg (fun y => D.screened P π d c t y true)
  unfold weightedUse uptake
  rw [← he, ← ProbDist.expect_const_mul]
  refine ((P.average π).expect_mono (g := fun _ => t) ?_).trans_eq
    ((P.average π).expect_const _)
  intro y
  rw [← mul_assoc]
  unfold screened
  split
  · rename_i hh
    exact (mul_le_mul_of_nonneg_right hh ((d y).nonneg true)).trans
      (mul_le_of_le_one_right ht ((d y).le_one true))
  simpa [ProbDist.dirac_apply] using ht

omit [MeasurableSingletonClass W] [IsProbabilityMeasure π] [OpensMeasurableSpace W]
    [CompactSpace W] in
theorem mixed_optimum :
    D.ruleRisk P π (fun y => ProbDist.dirac (P.posteriorAction π (D.regret c) y)) c =
      P.optimalRisk π (D.regret c) := by
  simp only [ruleRisk, policyRisk, optimalRisk, mixedLoss, ProbDist.expect_dirac]

end PricedChoice

end Rati.SLT.LawFamily
