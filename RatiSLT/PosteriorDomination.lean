/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Decision

/-! # Payoff stability under domination of one likelihood by another

The missing mass of the smaller likelihood bounds the difference of
posterior payoffs uniformly over all measurable payoffs in an interval.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Set Filter

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {g F G : W → ℝ} {a b : ℝ}

theorem integral_payoff_bounds (hi : Integrable F μ) (hn : 0 ≤ᵐ[μ] F)
    (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ x ∂μ, g x ∈ Icc a b) :
    Integrable (fun x => g x * F x) μ ∧
      (∫ x, g x * F x ∂μ) ∈ Icc (a * ∫ x, F x ∂μ) (b * ∫ x, F x ∂μ) := by
  have hu : Integrable (fun x => g x * F x) μ := by
    apply hi.bdd_mul (c := max |a| |b|) hg
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le.mpr (le_max_of_le_left (neg_le_abs _))).trans hx.1,
      hx.2.trans (le_max_of_le_right (le_abs_self _))⟩
  rw [← integral_const_mul, ← integral_const_mul]
  refine ⟨hu, integral_mono_ae (hi.const_mul a) hu ?_, integral_mono_ae hu (hi.const_mul b) ?_⟩
  · filter_upwards [hb, hn] with x hx hh using mul_le_mul_of_nonneg_right hx.1 hh
  filter_upwards [hb, hn] with x hx hh using mul_le_mul_of_nonneg_right hx.2 hh

private theorem missing_mass {s t u v : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hu : u ∈ Icc (a * s) (b * s)) (hv : v - u ∈ Icc (a * (t - s)) (b * (t - s))) :
    |u / s - v / t| ≤ (b - a) * (1 - s / t) := by
  have ht := hs.trans_le hst
  have hl := mul_le_mul_of_nonneg_right ((le_div_iff₀ hs).mpr hu.1) (sub_nonneg.mpr hst)
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr hu.2) (sub_nonneg.mpr hst)
  have he : (u / s) * (t - s) = (u / s) * t - u := by rw [mul_sub, div_mul_cancel₀ _ hs.ne']
  rw [he] at hl hh
  have ha : |u / s - v / t| * t = |(u / s - v / t) * t| := by
    rw [abs_mul, abs_of_pos ht]
  rw [← mul_le_mul_iff_left₀ ht, ha, sub_mul, div_mul_cancel₀ _ ht.ne',
    mul_assoc, sub_mul 1, div_mul_cancel₀ _ ht.ne', one_mul, abs_le]
  constructor <;> linarith only [hv.1, hv.2, hl, hh]

theorem posteriorMean_domination (hi : IntegrableOn F S μ) (hj : IntegrableOn G S μ)
    (hn : 0 ≤ᵐ[μ.restrict S] F) (he : F ≤ᵐ[μ.restrict S] G)
    (hp : 0 < ∫ x in S, F x ∂μ) (hg : AEStronglyMeasurable g (μ.restrict S))
    (hb : ∀ᵐ x ∂μ.restrict S, g x ∈ Icc a b) :
    |posteriorMean μ S g F - posteriorMean μ S g G| ≤
      (b - a) * (1 - (∫ x in S, F x ∂μ) / ∫ x in S, G x ∂μ) := by
  obtain ⟨hu, h₁⟩ := integral_payoff_bounds hi hn hg hb
  obtain ⟨hv, _⟩ := integral_payoff_bounds hj (hn.trans he) hg hb
  refine missing_mass hp (integral_mono_ae hi hj he) h₁ ?_
  have h₀ : 0 ≤ᵐ[μ.restrict S] (fun x => G x - F x) := he.mono fun _ hh => sub_nonneg.mpr hh
  have h₂ := (integral_payoff_bounds (hj.sub hi) h₀ hg hb).2
  simpa only [Pi.sub_apply, mul_sub, integral_sub hv hu, integral_sub hj hi] using h₂

end Rati.SLT
