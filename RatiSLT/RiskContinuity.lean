/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorPerturbation

/-! # Finite-horizon regret under a small change of prior

Regret is continuous for weak convergence under continuous
sampling laws. For a reweighted mixture a single component
gives a lower bound valid for every rule.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π : Measure W} [IsProbabilityMeasure π] {C : ℕ → ℝ}
    {d : ∀ n, Y n → ProbDist Bool ℝ} {s : ℝ}
variable {A : Type*} [Fintype A] (Q : LawFamily W A) (q : A → ProbDist Bool ℝ)
    (c : ℝ) (ρ : ℕ → ProbabilityMeasure W) (f : ℕ → ℕ) (t : unitInterval)

theorem continuous_ruleRisk (hQ : ∀ y, Continuous fun w => Q.law w y) :
    Continuous (fun μ : ProbabilityMeasure W => D.ruleRisk Q (μ : Measure W) q c) := by
  let g := fun w => (Q.law w).expect fun y => mixedLoss (D.regret c) w (q y)
  suffices h : Continuous g from
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨g, h⟩)
  unfold g
  simp only [mixedLoss, ProbDist.expect]
  refine continuous_finsetSum _ fun y _ => (hQ y).mul (continuous_finsetSum _ fun b _ => ?_)
  exact continuous_const.mul (continuous_actionRegret (D.reward_continuous c) b)

theorem reweighted_risk :
    D.ruleRisk Q (reweighted ρ f t : Measure W) q c =
      (1 - t.val) * D.ruleRisk Q (geometricMixture ρ : Measure W) q c +
        t.val * D.ruleRisk Q (geometricMixture (ρ ∘ f) : Measure W) q c := by
  unfold ruleRisk policyRisk
  exact reweighted_integral ρ f t
    (fun σ => Q.actionLoss_integrable (π := (σ : Measure W)) (D.bounded c).mixed q)

theorem reweighted_risk_lower (j : ℕ) :
    t.val * challengeWeight 0 j * D.ruleRisk Q (ρ (f j) : Measure W) q c ≤
      D.ruleRisk Q (reweighted ρ f t : Measure W) q c := by
  rw [reweighted_risk, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (D.mixture_risk (ρ ∘ f) Q q c j) t.property.1).trans
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr t.property.2)
      (D.ruleRisk_nonneg _ _ _ _)))

end PricedChoice

end Rati.SLT.LawFamily
