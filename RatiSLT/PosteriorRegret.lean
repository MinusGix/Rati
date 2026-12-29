/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ActionWitness
import Rati.Learning.AffineActions

/-! # Posterior reward maximization

Expected regret is the difference between the fully informed
value and the policy value. Minimizing posterior mean regret
is equivalent to maximizing posterior mean reward, with all ties
and zero predictive probability reports included.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W B Y : Type*} [MeasurableSpace W] [Fintype B] [Nonempty B] [Fintype Y]
    {π : Measure W} [IsProbabilityMeasure π] {L : W → B → ℝ}
variable {u : W → B → ℝ} (P : LawFamily W Y)

theorem posterior_difference {v w : W → ℝ} (hv : BoundedReport v)
    (hw : BoundedReport w) (y : Y) :
    P.posterior π (fun x => v x - w x) y = P.posterior π v y - P.posterior π w y := by
  have hi := integrableOn_univ.mp ((hv.moments (π := π) P y).first)
  have hj := integrableOn_univ.mp ((hw.moments (π := π) P y).first)
  simp only [posterior, PosteriorRisk.report, posteriorMean, setIntegral_univ, sub_mul]
  rw [integral_sub hi hj, sub_div]

def MaximizesReward (π : Measure W) (u : W → B → ℝ) (d : Y → B) : Prop :=
  ∀ y a, P.posterior π (fun w => u w a) y ≤ P.posterior π (fun w => u w (d y)) y

def policyValue (π : Measure W) (u : W → B → ℝ) (d : Y → B) :=
  ∫ w, (P.law w).expect (fun y => u w (d y)) ∂π

variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]

theorem bounded_regret (hu : ∀ a, Continuous (fun w => u w a)) :
    BoundedLoss (actionRegret u) :=
  .of_continuous (continuous_actionRegret hu) (actionRegret_nonneg _)

theorem posterior_optimal_iff (hu : ∀ a, Continuous (fun w => u w a)) (d : Y → B) :
    P.PosteriorOptimal π (actionRegret u) d ↔ P.MaximizesReward π u d := by
  have he (y a) : P.posterior π (fun w => actionRegret u w a) y =
      P.posterior π (fun w => finMax (u w)) y - P.posterior π (fun w => u w a) y :=
    P.posterior_difference (.of_continuous (continuous_action_value hu))
      (.of_continuous (hu a)) y
  simp only [PosteriorOptimal, MaximizesReward, he, sub_le_sub_iff_left]

theorem regret_value (hu : ∀ a, Continuous (fun w => u w a)) (d : Y → B) :
    P.policyRisk π (actionRegret u) d =
      (∫ w, finMax (u w) ∂π) - P.policyValue π u d := by
  have hi : Integrable (fun w => finMax (u w)) π :=
    (continuous_action_value hu).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun w => (P.law w).expect (fun y => u w (d y))) π := by
    refine integrable_finsetSum _ fun y _ => ?_
    simp_rw [mul_comm (_ : ℝ) (u _ _)]
    exact integrableOn_univ.mp ((BoundedReport.of_continuous (hu (d y))).moments P y).first
  unfold policyRisk policyValue
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  exact .of_forall fun w => by
    simp only [actionRegret, ProbDist.expect, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]

theorem optimalRisk_eq_gap (hu : ∀ a, Continuous (fun w => u w a))
    {d : Y → B} (h : P.MaximizesReward π u d) :
    P.optimalRisk π (actionRegret u) = (∫ w, finMax (u w) ∂π) - P.policyValue π u d := by
  rw [← ((P.posterior_optimal_iff hu d).mpr h).risk_eq (bounded_regret hu),
    P.regret_value hu]

end Rati.SLT.LawFamily
