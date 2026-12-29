/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WeightedPrediction
import RatiSLT.RescaledVolumes

/-! # Experiments at a distinguished state

The discrepancy K is in units of signal, so a typical local
alternative has K of order 1/T. A tilt is a normalized change
of sampling law at the truth that suppresses alternatives.
Its moment bounds can depend on the requested strength.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {Y : ℕ → Type*} [∀ n, Fintype (Y n)]
    {P : ∀ n, LawFamily W (Y n)} {x : W} {K g : W → ℝ} {T : ℕ → ℝ}
    {π : Measure W} [IsProbabilityMeasure π] {l m : ℝ}

structure Tilt {A : Type*} [Fintype A] (Q : LawFamily W A) (x : W)
    (K : W → ℝ) (u B : ℝ) (f : A → ℝ) : Prop where
  pos : ∀ y, 0 < f y
  unit : (Q.law x).expect f = 1
  second : (Q.law x).expect (fun y => f y ^ 2) ≤ B
  inverse : (Q.law x).expect (fun y => (f y)⁻¹) ≤ B
  suppress : ∀ w, (Q.law w).expect f ≤ Real.exp (-(u * K w))

structure EndpointScale (P : ∀ n, LawFamily W (Y n)) (x : W)
    (K : W → ℝ) (T : ℕ → ℝ) : Prop where
  grows : Tendsto T atTop atTop
  measurable : Measurable K
  nonneg : ∀ w, 0 ≤ K w
  close : ∀ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ w,
    K w ≤ (c * T n)⁻¹ → tvDist ((P n).law x) ((P n).law w) ≤ δ
  tilts : ∀ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ n in atTop,
    ∃ f, Tilt (P n) x K (c * T n) B f

variable [MeasurableSingletonClass W]

theorem Tilt.posterior {A : Type*} [Fintype A] {Q : LawFamily W A}
    {f : A → ℝ} {u B : ℝ} (h : Tilt Q x K u B f)
    (hu : 0 ≤ u) (hk : Measurable K) (h₀ : ∀ w, 0 ≤ K w)
    (hg : BoundedReport g) (hn : ∀ w, 0 ≤ g w) :
    π.real {x} * (Q.law x).expect (fun y => Q.posterior π g y * f y) ≤
      laplaceIntegral (weightedPrior π g) univ K u := by
  let _ := hg.finite_weight (π := π)
  refine (Q.posterior_weight_bound hg hn _ (fun y => (h.pos y).le)).trans ?_
  rw [laplaceIntegral, setIntegral_univ]
  apply integral_mono (Q.integrable_law_expect _ f) _ h.suppress
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards with w
  simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hu (h₀ w)

theorem EndpointScale.posterior_tilts (he : EndpointScale P x K T)
    (hg : BoundedReport g) (hn : ∀ w, 0 ≤ g w) (hp : 0 < π.real {x})
    (hv : HasLLCExponentsOn (weightedPrior π g) univ K l m) (hl : 0 < l)
    {b : ℝ} (hb : 0 < b) :
    ∃ B > (0 : ℝ), ∀ᶠ n in atTop, ∃ f : Y n → ℝ,
      (∀ y, 0 < f y) ∧ ((P n).law x).expect f = 1 ∧
      ((P n).law x).expect (fun y => f y ^ 2) ≤ B ∧
      ((P n).law x).expect (fun y => (f y)⁻¹) ≤ B ∧
      ((P n).law x).expect (fun y => (P n).posterior π g y * f y) ≤
        b * laplaceScale l m (T n) := by
  let _ := hg.finite_weight (π := π)
  obtain ⟨c, hc, hu⟩ := rescaled_laplace_upper hv hl (measure_ne_top _ _)
    he.measurable he.nonneg (mul_pos hp hb)
  obtain ⟨B, hB, ht⟩ := he.tilts c hc
  refine ⟨B, hB, ?_⟩
  filter_upwards [ht, he.grows.eventually hu, he.grows.eventually (eventually_ge_atTop 0)]
    with n hh h₁ h₂
  obtain ⟨f, hf⟩ := hh
  refine ⟨f, hf.pos, hf.unit, hf.second, hf.inverse, (mul_le_mul_iff_right₀ hp).mp ?_⟩
  rw [← mul_assoc _ b]
  exact (hf.posterior (mul_nonneg hc.le h₂) he.measurable he.nonneg hg hn).trans h₁

end Rati.SLT.LawFamily
