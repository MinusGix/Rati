/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TailMixture

/-! # A square-cost bound for approximating a posterior by prior tails

Let R be the largest feasible reward magnitude. Restrict to magnitudes
above a and multiply by |x|/R. The discarded posterior probability is
at most the square cost deficit divided by R² - a². The same estimate
controls every measurable payoff in the unit interval.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {a b c x y u l r t ε : ℝ}
  {L : ℕ → ℝ → ℝ} {n : ℕ}

namespace Tail
variable {R : ℝ}

theorem integrable_density [IsFiniteMeasure μ] (a : ℝ) (hF : Continuous F) :
    IntegrableOn (density a F) unitInterval μ :=
  ((continuous_abs.mul (continuous_slice hF)).integrableOn_Icc).indicator
    (outside_measurable _)

theorem density_bounds (hp : ∀ x, 0 < slice F x) (a : ℝ) (hx : |x| ≤ R) :
    density a F x ∈ Icc 0 (R * slice F x) := by
  have hr := (abs_nonneg x).trans hx
  unfold density
  by_cases ha : x ∈ outside a
  · rw [indicator_of_mem ha]
    exact ⟨mul_nonneg (abs_nonneg _) (hp _).le, mul_le_mul_of_nonneg_right hx (hp _).le⟩
  rw [indicator_of_notMem ha]
  exact left_mem_Icc.mpr (mul_nonneg hr (hp _).le)

theorem density_lower (ha : 0 ≤ a) (hp : ∀ x, 0 < slice F x) (hx : |x| ≤ R) :
    R * ((x ^ 2 - a ^ 2) * slice F x) ≤ (R ^ 2 - a ^ 2) * density a F x := by
  have hr := (abs_nonneg x).trans hx
  unfold density
  rcases lt_or_ge a |x| with hl | hl
  · rw [indicator_of_mem (show x ∈ outside a from hl), ← mul_assoc, ← mul_assoc,
      ← sq_abs x]
    apply mul_le_mul_of_nonneg_right _ (hp _).le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx)
      (add_nonneg (mul_nonneg hr (abs_nonneg x)) (sq_nonneg a))]
  rw [indicator_of_notMem (show x ∉ outside a from hl.not_gt), mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sq_le_sq.mpr
      (hl.trans_eq (abs_of_nonneg ha).symm))) (hp _).le)

variable [IsFiniteMeasure μ] (hμ : μ unitInterval ≠ 0) (ha : a ∈ Ico 0 (priorRadius μ))
  (hF : Continuous F) (hf : ∀ x, 0 < F x)
include hμ ha hF hf

theorem positive : 0 < ∫ x in unitInterval, density a F x ∂μ := by
  have hp := slice_positive hF hf
  have hn : 0 ≤ᵐ[μ.restrict unitInterval] density a F := ae_of_all _ fun x =>
    (density_bounds hp a (R := |x|) le_rfl).1
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn (integrable_density _ hF)]
  refine lt_of_lt_of_le (pos_iff_ne_zero.mpr ((lt_priorRadius hμ).mp ha.2))
    (measure_mono (inter_subset_inter_left _ ?_))
  intro x hx
  rw [Function.mem_support, density, indicator_of_mem hx]
  exact (mul_pos (ha.1.trans_lt hx) (hp _)).ne'

theorem missing :
    1 - (∫ x in unitInterval, density a F x ∂μ) /
      (∫ x in unitInterval, priorRadius μ * slice F x ∂μ) ≤
        (priorRadius μ ^ 2 - priorCost μ (slice F)) / (priorRadius μ ^ 2 - a ^ 2) := by
  have hr := ha.1.trans_lt ha.2
  have hd := sub_pos.mpr (sq_lt_sq' (by linarith only [ha.1, hr]) ha.2)
  have he := prior_mass_pos hμ (continuous_slice hF) (slice_positive hF hf)
  have hi : IntegrableOn (slice F) unitInterval μ := (continuous_slice hF).integrableOn_Icc
  have hj : IntegrableOn (fun x => x ^ 2 * slice F x) unitInterval μ :=
    ((continuous_id'.pow 2).mul (continuous_slice hF)).integrableOn_Icc
  have hl : (∫ x in unitInterval, priorRadius μ * ((x ^ 2 - a ^ 2) * slice F x) ∂μ) ≤
      ∫ x in unitInterval, (priorRadius μ ^ 2 - a ^ 2) * density a F x ∂μ := by
    refine integral_mono_ae ?_ ((integrable_density a hF).const_mul _)
      (((reward_compact hμ).ae_le continuous_abs).mono fun _ hx =>
        density_lower ha.1 (slice_positive hF hf) hx)
    simp only [sub_mul]
    exact (hj.sub (hi.const_mul _)).const_mul _
  rw [integral_const_mul, integral_const_mul] at hl
  simp only [integral_const_mul, sub_mul, integral_sub hj (hi.const_mul (a ^ 2))] at hl
  rw [integral_const_mul, priorCost, posteriorMean]
  field_simp
  linarith only [hl]


/-- The cost deficit controls the error uniformly over bounded
measurable payoffs, even for a posterior far from its asymptotic regime. -/
theorem comparison (hg : AEStronglyMeasurable g (μ.restrict unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict unitInterval, g x ∈ Icc l u) (hlu : l ≤ u) :
    |posteriorMean μ unitInterval g (density a F) - posteriorMean μ unitInterval g (slice F)| ≤
      (u - l) * ((priorRadius μ ^ 2 - priorCost μ (slice F)) / (priorRadius μ ^ 2 - a ^ 2)) := by
  have hs := (reward_compact hμ).ae_le continuous_abs
  have hi : IntegrableOn (slice F) unitInterval μ := (continuous_slice hF).integrableOn_Icc
  have hh := posteriorMean_domination (integrable_density a hF) (hi.const_mul (priorRadius μ))
    (hs.mono fun x hx => (density_bounds (slice_positive hF hf) a hx).1)
    (hs.mono fun x hx => (density_bounds (slice_positive hF hf) a hx).2)
    (positive hμ ha hF hf) hg hb
  rw [posteriorMean_scale (ha.1.trans_lt ha.2).ne'] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (missing hμ ha hF hf) (sub_nonneg.mpr hlu))

theorem envelope {d e : ℝ} (hg : AEStronglyMeasurable g (μ.restrict unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict unitInterval, g x ∈ Icc d e) (hde : d ≤ e)
    (ht : ∀ t ∈ Ico a (priorRadius μ), mean μ t g ∈ Icc l u) :
    let δ := (e - d) *
      ((priorRadius μ ^ 2 - priorCost μ (slice F)) / (priorRadius μ ^ 2 - a ^ 2))
    posteriorMean μ unitInterval g (slice F) ∈ Icc (l - δ) (u + δ) := by
  have hi : IntegrableOn g unitInterval μ := by
    have hh := (integral_payoff_bounds (integrable_const (1 : ℝ))
      (ae_of_all _ fun _ => zero_le_one) hg hb).1
    simpa only [IntegrableOn, mul_one] using hh
  have h₁ := bounds hμ hi hF (fun x => (hf x).le) (positive hμ ha hF hf) ht
  have h₂ := abs_le.mp (comparison hμ ha hF hf hg hb hde)
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

end Tail
end Rati.SLT.ProductModel
