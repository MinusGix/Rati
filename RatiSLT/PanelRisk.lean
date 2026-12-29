/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionRadius
import RatiSLT.ActionWitness
import Rati.Learning.PanelEstimator

/-! # Posterior risk from the finite-panel modulus

The posterior mean under any prior has integrated squared loss
at most half the squared modulus. An equal-weight prior on two
truths forces at least one eighth, even for the posterior mean.
The hard prior may depend on the experimental design.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter Experiments Panels
open scoped ENNReal Topology

variable {I W : Type*} [Fintype I] [DecidableEq I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
    [TopologicalSpace W] [MeasurableSpace W] [CompactSpace W] [Nonempty W]
    {M : Mixtures W} {P : LawFamily W (Panels.Data N Y)}

/-- The same two-point prior works for every estimator. -/
theorem panel_prior_lower [MeasurableSingletonClass W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (hg : Continuous g) :
    ∃ z : Bool → W, ∀ f, modulus N p g ^ 2 / 8 ≤
      P.squareLoss (listPrior z : Measure W) g f := by
  obtain ⟨x, y, h, hm⟩ := modulus_attained N hp hg
  refine ⟨fun b => if b then x else y, fun f => ?_⟩
  rw [hm, squareLoss_eq, listPrior_integral, Fintype.card_bool, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, riskAt, he]
  linarith only [two_values h (g x) (g y) f]

theorem panel_bayes_lower [MeasurableSingletonClass W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (hg : Continuous g) :
    ∃ z : Bool → W, modulus N p g ^ 2 / 8 ≤ P.bayesLoss (listPrior z : Measure W) g := by
  obtain ⟨z, hz⟩ := panel_prior_lower he hp hg
  exact ⟨z, hz _⟩

theorem panel_bayes_upper [OpensMeasurableSpace W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (π : Measure W) [IsProbabilityMeasure π] :
    P.bayesLoss π g ≤ modulus N p g ^ 2 / 2 := by
  refine (P.bayesLoss_le_minimaxMSE (.of_continuous hg)).trans ?_
  rw [he]
  exact mse_upper N hp ha hg hm

theorem panel_prior_comparison [MeasurableSingletonClass W] [OpensMeasurableSpace W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) :
    ∃ z : Bool → W, ∀ π : Measure W, IsProbabilityMeasure π →
      P.bayesLoss π g ≤ 4 * P.bayesLoss (listPrior z : Measure W) g := by
  obtain ⟨z, hz⟩ := panel_bayes_lower he hp hg
  exact ⟨z, fun π _ => (panel_bayes_upper he hp ha hg hm π).trans (by linarith only [hz])⟩

end Rati.SLT.LawFamily
