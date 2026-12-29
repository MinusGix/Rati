/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ReportRisk
import RatiSLT.PopulationMean

/-! # Distinct decisions under nearly identical predictive laws

If two priors restrict a report to intervals a distance d apart,
their equal mixture has Bayes risk at least d²/4 times the overlap
of the two predictive laws. Neither prior has to be discrete.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y] {g : W → ℝ}
    {π ρ : ProbabilityMeasure W} {a b : ℝ}

/-- Start by flipping a fair coin to select the prior. -/
def equalPrior (π ρ : ProbabilityMeasure W) :=
  populationMix π ρ (u := 1/2) (v := 1/2) (by norm_num) (by norm_num) (by norm_num)

theorem equalPrior_diffuse (hπ : NullSingletonClass (π : Measure W))
    (hρ : NullSingletonClass (ρ : Measure W)) :
    NullSingletonClass (equalPrior π ρ : Measure W) :=
  ⟨fun w => by simp [equalPrior, populationMix]⟩

theorem squareLoss_equalPrior (P : LawFamily W Y) (hg : BoundedReport g) (f : Y → ℝ) :
    P.squareLoss (equalPrior π ρ : Measure W) g f =
      1/2 * P.squareLoss (π : Measure W) g f + 1/2 * P.squareLoss (ρ : Measure W) g f := by
  simp only [squareLoss_eq]
  exact populationMean_mix π ρ _ _ _ (P.riskAt_integrable hg f) (P.riskAt_integrable hg f)

private theorem loss_floor (P : LawFamily W Y) (hg : BoundedReport g)
    (f h : Y → ℝ) (hl : ∀ᵐ w ∂(π : Measure W), ∀ y, h y ≤ (f y - g w) ^ 2) :
    (P.population π).expect h ≤ P.squareLoss (π : Measure W) g f := by
  rw [squareLoss_eq, population, average_expect]
  exact integral_mono_ae (integrable_finsetSum _ (fun y _ => (P.integrable _ y).mul_const _))
    (P.riskAt_integrable hg _) (hl.mono fun w hw => (P.law w).expect_mono hw)

theorem predictive_lower (P : LawFamily W Y) (hg : BoundedReport g) (hab : a ≤ b)
    (hl : ∀ᵐ w ∂(π : Measure W), g w ≤ a) (hr : ∀ᵐ w ∂(ρ : Measure W), b ≤ g w)
    (f : Y → ℝ) :
    (b - a) ^ 2 / 4 * (1 - tvDist (P.population π) (P.population ρ)) ≤
      P.squareLoss (equalPrior π ρ : Measure W) g f := by
  let l := fun y => max 0 (f y - a)
  let r := fun y => max 0 (b - f y)
  have h₁ := loss_floor (π := π) P hg f (fun y => l y ^ 2) (by
    filter_upwards [hl] with w hw y
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (le_max_left _ _ : 0 ≤ l y)]
    exact max_le (abs_nonneg _) ((sub_le_sub (le_refl _) hw).trans (le_abs_self _)))
  have h₂ := loss_floor (π := ρ) P hg f (fun y => r y ^ 2) (by
    filter_upwards [hr] with w hw y
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (le_max_left _ _ : 0 ≤ r y), abs_sub_comm]
    exact max_le (abs_nonneg _) ((sub_le_sub hw (le_refl _)).trans (le_abs_self _)))
  have h₃ : (b - a) ^ 2 / 2 * (1 - tvDist (P.population π) (P.population ρ)) ≤
      (P.population π).expect (fun y => l y ^ 2) + (P.population ρ).expect (fun y => r y ^ 2) := by
    refine two_point_loss _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) fun y => ?_
    have hs : b - a ≤ l y + r y := by
      exact le_trans (by linarith : b - a ≤ (f y - a) + (b - f y))
        (add_le_add (le_max_right _ _) (le_max_right _ _))
    nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr hab) hs 2, sq_nonneg (l y - r y)]
  rw [P.squareLoss_equalPrior hg]
  linarith only [h₁, h₂, h₃]

theorem predictive_bayes_lower (P : LawFamily W Y) (hg : BoundedReport g) (hab : a ≤ b)
    (hl : ∀ᵐ w ∂(π : Measure W), g w ≤ a) (hr : ∀ᵐ w ∂(ρ : Measure W), b ≤ g w) :
    (b - a) ^ 2 / 4 * (1 - tvDist (P.population π) (P.population ρ)) ≤
      P.bayesLoss (equalPrior π ρ : Measure W) g :=
  P.predictive_lower hg hab hl hr _

end Rati.SLT.LawFamily
