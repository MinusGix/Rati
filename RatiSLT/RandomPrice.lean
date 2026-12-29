/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixedActions
import RatiSLT.PosteriorAdvantage
import RatiSLT.WeightedPrediction

/-! # A randomized rule at changing prices

The rule may randomize separately at every record. Keep it
fixed while varying the price. The integrated cost of its
expensive decisions is an integral against the weighted prior.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y]
    (P : LawFamily W Y) (π : Measure W) [IsProbabilityMeasure π]
    (d : Y → ProbDist Bool ℝ)

/-- Probability that the rule takes the costly action at state w. -/
def uptake (w : W) := (P.law w).expect fun y => d y true

theorem uptake_mem (w : W) : P.uptake d w ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun y _ => mul_nonneg ((P.law w).nonneg y) ((d y).nonneg _),
    ((P.law w).expect_mono (g := fun _ => 1) (fun y => (d y).le_one true)).trans_eq
      ((P.law w).expect_const _)⟩

theorem uptake_integrable (g : W → ℝ) (hg : BoundedReport g) :
    Integrable (fun w => g w * P.uptake d w) π := by
  simp only [uptake, ProbDist.expect, Finset.mul_sum, ← mul_assoc]
  exact integrable_finsetSum _ fun y _ => (P.predictiveMoment_integrable hg y).mul_const _

omit [IsProbabilityMeasure π] in
theorem uptake_integral {g : W → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w) :
    (∫ w, g w * P.uptake d w ∂π) = ∫ w, P.uptake d w ∂weightedPrior π g := by
  rw [weightedPrior, integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

namespace PricedChoice
variable [TopologicalSpace W] (D : PricedChoice W) (c : ℝ)

/-- Regret integrated over both the prior and the randomized rule. -/
def ruleRisk := P.policyRisk π (mixedLoss (D.regret c)) d

/-- Integrated unpriced loss contributed by costly decisions. -/
def weightedUse := ∫ w, P.uptake d w ∂weightedPrior π D.costly

omit [IsProbabilityMeasure π] in
theorem weightedUse_nonneg : 0 ≤ D.weightedUse P π d :=
  integral_nonneg fun w => (P.uptake_mem d w).1

omit [IsProbabilityMeasure π] in
theorem ruleRisk_nonneg : 0 ≤ D.ruleRisk P π d c := by
  apply P.policyRisk_nonneg
  intro w p
  rw [mixedLoss, ProbDist.expect, regret]
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (p.nonneg a) (actionRegret_nonneg (D.reward c) w a)

theorem state_risk (w : W) :
    (P.law w).expect (fun y => mixedLoss (D.regret c) w (d y)) =
      D.regret c w false + c * (D.costly w * P.uptake d w) - D.safe w * P.uptake d w := by
  rw [uptake, ← ProbDist.expect_const_mul, ← ProbDist.expect_const_mul,
    ← ProbDist.expect_const_mul, ← (P.law w).expect_const (D.regret c w false),
    ← ProbDist.expect_add, ← ProbDist.expect_sub]
  refine congrArg _ (funext fun y => ?_)
  rw [mixedLoss, ProbDist.expect, Fintype.sum_bool]
  have hh := (d y).sum_eq_one
  rw [Fintype.sum_bool] at hh
  linear_combination D.regret c w false * hh - d y true * D.regret_gap c w

variable [OpensMeasurableSpace W] [CompactSpace W]

theorem risk_balance :
    D.ruleRisk P π d c + (∫ w, D.safe w * P.uptake d w ∂π) =
      (∫ w, D.regret c w false ∂π) + c * D.weightedUse P π d := by
  have hi := P.actionLoss_integrable (π := π) (D.bounded c).mixed d
  have ha := P.uptake_integrable π d _ (.of_continuous D.safe_continuous)
  have hb := P.uptake_integrable π d _ (.of_continuous D.costly_continuous)
  have hr : Integrable (fun w => D.regret c w false) π := by
    simpa only [ProbDist.expect_const] using
      P.actionLoss_integrable (π := π) (D.bounded c) (fun _ => false)
  rw [ruleRisk, policyRisk, weightedUse, ← P.uptake_integral π d D.costly_continuous.measurable
    D.costly_nonneg, ← integral_const_mul, ← integral_add hi ha, ← integral_add hr (hb.const_mul c)]
  exact integral_congr_ae (.of_forall fun w => by simp only [D.state_risk, sub_add_cancel])

end PricedChoice

end Rati.SLT.LawFamily
