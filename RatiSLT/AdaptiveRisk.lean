/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveWeights

/-! # From the optimum selected loss to the relative effect in mean risk

The latent odds are set before the actions. The null odds can be any
measurable function of the data within the budget. The threshold rule
is within an explicit additive error of optimal for the arithmetic
effect and is exactly optimal for the underlying selected mean.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
open Selection
variable {R : Ω → ℝ} {b ρ : ℝ}

def policyCost (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (R : Ω → ℝ) (ρ : ℝ) (ω : Ω) :=
  withNull (R ω) ρ (likelihood (D n) (fun i => Y n i ω))

def policyMean (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (R : Ω → ℝ) (ρ : ℝ) :=
  ModelEffect.change (∫ ω, policyCost D Y n R 0 ω ∂P) (∫ ω, policyCost D Y n R ρ ω ∂P)

def policyAverage (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (R : Ω → ℝ) (ρ : ℝ) :=
  ∫ ω, relative (D n) (fun i => Y n i ω) (R ω) ρ ∂P

theorem selectedRisk_eq (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (hr : ∀ ω, 0 ≤ R ω) :
    selectedRisk P D Y n R =
      time (D n) * (∫ ω, policyCost D Y n R 0 ω ∂P) / ∫ ω, inclusion D Y n R ω ∂P := by
  rw [selectedRisk, weightedMean, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [riskSample, scaledRisk, inclusion, policyCost,
    without_latent (continuous_likelihood _ _) (likelihood_pos _ _) (hr ω)]
  ring

private theorem integrable_cost (hx : IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ i, |D n i| ≤ 1) (ht : 1 ≤ strength (D n))
    (hr : Allowed b R) (hs : 0 ≤ ρ) : Integrable (policyCost D Y n R ρ) P := by
  refine (integrable_const (1 + ρ / 2)).mono'
    (measurable_cost hx hr.1 measurable_const).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  let F := likelihood (D n) (fun i => Y n i ω)
  have hc : Continuous F := continuous_likelihood _ _
  have hp : ∀ x, 0 < F x := likelihood_pos _ _
  have hv := (hr.2 ω).1
  have hu := (withNull_bounds hc hp hv hs (factor_upper hd ht (fun i => Y n i ω))).2
  have hm := slab_mem hc hp hv
  change ‖withNull (R ω) ρ F‖ ≤ _
  rw [Real.norm_of_nonneg (withNull_pos hc hp hv hs).le]
  refine hu.trans (add_le_add ?_ (mul_le_of_le_one_right (by positivity) hm.2))
  rw [without_latent hc hp hv]
  exact (mul_le_of_le_one_right hm.1.le (directCost_lt_one hc hp).le).trans hm.2

theorem policy_bounds (hx : IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ i, |D n i| ≤ 1) (ht : 1 ≤ strength (D n))
    (hb : 0 ≤ b) (hr : Allowed b R) (hs : 0 ≤ ρ) :
    ModelEffect.Bounds (∫ ω, policyCost D Y n R 0 ω ∂P) (∫ ω, policyCost D Y n R ρ ω ∂P)
      (∫ ω, inclusion D Y n R ω ∂P) ρ (allowance (time (D n))) := by
  have h := (sampleModel hx).problem (mul_nonneg (root_pos (D n)).le hb)
  have hi := h.weight (inclusion_meas hx hr.1) (inclusion_mem D Y n hr)
  refine ModelEffect.Bounds.integral (fun ω => ?_)
    (integrable_cost hx hd ht hr le_rfl) (integrable_cost hx hd ht hr hs) hi.weight
  let F := likelihood (D n) (fun i => Y n i ω)
  have hc : Continuous F := continuous_likelihood _ _
  have hp : ∀ x, 0 < F x := likelihood_pos _ _
  have hv := (hr.2 ω).1
  have hu : factor F ≤ allowance (time (D n)) := factor_upper hd ht _
  obtain ⟨hl, hh⟩ := withNull_bounds hc hp hv hs hu
  exact ⟨withNull_pos hc hp hv le_rfl, withNull_pos hc hp hv hs, (slab_mem hc hp hv).1,
    hs, (factor_pos hc hp).le.trans hu, hl, hh⟩

def upperEffect (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (b ρ : ℝ) :=
  ModelEffect.fraction (time (D n) * ρ) (minimumRisk P D Y n (root (D n) * b))

theorem policy_le (hx : IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ i, |D n i| ≤ 1) (ht : 1 ≤ strength (D n))
    (hb : 0 ≤ b) (hr : Allowed b R) (hs : 0 ≤ ρ) :
    policyMean P D Y n R ρ ≤ upperEffect P D Y n b ρ := by
  have hp : 0 < minimumRisk P D Y n (root (D n) * b) := by
    have hv := policy_bounds hx hd ht hb (threshold_allowed hx hb) hs
    rw [← threshold_eq hx hb, selectedRisk_eq _ _ _ _ (fun ω => ((threshold_allowed hx hb).2 ω).1)]
    exact div_pos (mul_pos (time_pos _) hv.base) hv.mass
  have he := (policy_bounds hx hd ht hb hr hs).le
  rw [← ModelEffect.fraction_scale ρ (time_pos (D n)),
    ← selectedRisk_eq P D Y n (fun ω => (hr.2 ω).1)] at he
  unfold upperEffect
  refine he.trans (div_le_div_of_nonneg_left (mul_nonneg (time_pos _).le hs) ?_ ?_)
  · have := time_pos (D n)
    positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (minimumRisk_le hx hb hr) zero_le_two) le_rfl

theorem threshold_error (hx : IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ i, |D n i| ≤ 1) (ht : 1 ≤ strength (D n))
    (hb : 0 ≤ b) (hs : 0 ≤ ρ) (hu : ρ ≤ 1) :
    upperEffect P D Y n b ρ - policyMean P D Y n (thresholdNull P D Y n b) ρ ≤
      ρ * (1 + 2 * allowance (time (D n))) := by
  have hr := threshold_allowed hx hb
  rw [upperEffect, ← threshold_eq hx hb, selectedRisk_eq P D Y n (fun ω => (hr.2 ω).1),
    ModelEffect.fraction_scale ρ (time_pos (D n))]
  exact (policy_bounds hx hd ht hb hr hs).small hu

end Rati.SLT.DiscountProbe.Local
