/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MeanLoss

/-! # Fractional exponential envelopes for the posterior

Bounding costs by a small exponential of the loss permits a linear
tradeoff between the tilt and the random multiplicative constant.
-/

noncomputable section
namespace Rati.SLT
open SingularLearningTheory MeasureTheory Filter
open scoped ENNReal

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {K g L : W → ℝ} {l m : ℝ}

theorem posteriorMean_const_mul (μ : Measure W) (S : Set W) (g F : W → ℝ) (c : ℝ) :
    posteriorMean μ S (fun w => c * g w) F = c * posteriorMean μ S g F := by
  simp only [posteriorMean, mul_assoc, integral_const_mul, mul_div_assoc]

theorem rpow_bound_exp {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) :
    ∃ B > (0 : ℝ), ∀ x ≥ (0 : ℝ), x ^ r ≤ B * Real.exp (c * x) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((isLittleO_rpow_exp_pos_mul_atTop r hc).bound zero_lt_one)
  let B := max 1 ((max T 0) ^ r)
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨B, zero_lt_one.trans_le hb, fun x hx => ?_⟩
  rcases le_total T x with h | h
  · have he := hT x h
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx _), one_mul,
      Real.norm_eq_abs, Real.abs_exp] at he
    exact he.trans (le_mul_of_one_le_left (Real.exp_pos _).le hb)
  · refine (Real.rpow_le_rpow hx (h.trans (le_max_left T 0)) hr).trans ?_
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans hb)
      (Real.one_le_exp_iff.mpr (mul_nonneg hc.le hx)))

theorem gibbsCost_nonneg (hS : MeasurableSet S) (hg : ∀ w ∈ S, 0 ≤ g w) (t : ℝ) :
    0 ≤ gibbsCost μ S g L t := by
  refine div_nonneg ?_ (integral_nonneg fun _ => (Real.exp_pos _).le)
  exact setIntegral_nonneg hS fun w hw => mul_nonneg (hg w hw) (Real.exp_pos _).le

theorem exp_fraction_le {γ y : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    Real.exp (γ * y) ≤ 1 + Real.exp y := by
  rcases le_total y 0 with h | h
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hγ h)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left h hγ')).trans
      (le_add_of_nonneg_left zero_le_one)

/-- Uniform in the data-dependent slack D, the design scale t, the
choice of measurable cost, and the fraction γ of the exponential tilt. -/
theorem uniform_fractional_envelope (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ A > (0 : ℝ), ∀ t ≥ (2 : ℝ), ∀ D : ℝ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ F g : W → ℝ,
      Measurable F → Measurable g → LikelihoodBounds S K F c C D t →
      (∀ w ∈ S, 0 ≤ g w ∧ g w ≤ Real.exp (γ * (c / 2) * (t * K w))) →
      posteriorMean μ S g F ≤ A * Real.exp (2 * γ * D) := by
  obtain ⟨A, hA, he⟩ := uniform_posterior_envelope h hS hμ hK h₀ hc hC
  refine ⟨1 + A, by positivity, fun t ht D γ hγ F g hF hg hL hcost => ?_⟩
  have hu := he t ht D 1 F (fun w => Real.exp (-(2 * γ * D)) * g w)
    hF (measurable_const.mul hg) hL (fun w hw => by
      refine ⟨mul_nonneg (Real.exp_pos _).le (hcost w hw).1, ?_⟩
      refine (mul_le_mul_of_nonneg_left (hcost w hw).2 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, show -(2 * γ * D) + γ * (c / 2) * (t * K w) =
        γ * (t * (c / 2 * K w) - 2 * D) by ring]
      exact exp_fraction_le hγ.1 hγ.2)
  rw [posteriorMean_const_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm] at hu
  exact hu

end Rati.SLT
