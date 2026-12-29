/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorRadius
import RatiSLT.PosteriorL1

/-! # Prior mass at the largest attainable reward

When the outermost radius has positive prior mass, the posterior
converges in total variation to the prior conditioned there. An
atom at one sign keeps its exact odds against the opposite atom.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g w : ℝ → ℝ} {x y a b c C : ℝ}
  {L K : ℕ → ℝ → ℝ} {n : ℕ}
variable {r p q : ℝ}
variable {l u v ε : ℝ}
open Edge

def shell (b : ℝ) := (edge b).indicator (1 : ℝ → ℝ)

def relativeSlice (F : ℝ → ℝ) (b x : ℝ) := (slice F b)⁻¹ * slice F x

theorem relativeSlice_eq (hc : Continuous F) (hp : ∀ x, 0 < F x) (hx : |x| = b) :
    relativeSlice F b x = 1 := by
  rw [relativeSlice, ← hx, abs_slice_eq, inv_mul_cancel₀ (slice_positive hc hp x).ne']

theorem shell_abs (b x : ℝ) : |shell b x| ≤ 1 := by
  by_cases hx : x ∈ edge b <;> simp [shell, hx]

theorem shell_nonneg (b x : ℝ) : 0 ≤ shell b x := indicator_nonneg (fun _ _ => zero_le_one) x

theorem shell_integral (μ : Measure ℝ) (b : ℝ) :
    (∫ x in unitInterval, shell b x ∂μ) = μ.real (unitInterval ∩ edge b) := by
  simp only [shell, setIntegral_indicator (edge_measurable b), Pi.one_apply, setIntegral_const,
    smul_eq_mul, mul_one]

theorem shell_posterior (μ : Measure ℝ) (b : ℝ) (g : ℝ → ℝ) :
    posteriorMean μ unitInterval g (shell b) =
      (∫ x in unitInterval ∩ edge b, g x ∂μ) / μ.real (unitInterval ∩ edge b) := by
  have he (x : ℝ) : g x * shell b x = (edge b).indicator g x := by
    by_cases hx : x ∈ edge b <;> simp [shell, hx]
  simp only [posteriorMean, shell_integral, he, setIntegral_indicator (edge_measurable b)]

namespace RadialSelection
variable (h : RadialSelection L r) (hb : b ∈ Icc (0 : ℝ) 1) (hr : b ≤ r)
include h hb hr

theorem relative_limit (hx : |x| ≤ b) :
    Tendsto (fun n => relativeSlice (L n) b x) atTop (𝓝 (shell b x)) := by
  rcases hx.eq_or_lt with he | he
  · simp only [relativeSlice_eq (h.cont _) (h.pos _) he, shell,
      indicator_of_mem (show x ∈ edge b from he), Pi.one_apply, tendsto_const_nhds]
  rw [shell, indicator_of_notMem (show x ∉ edge b from he.ne)]
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans
    (mul_pos (inv_pos.mpr (slice_positive (h.cont n) (h.pos n) b))
      (slice_positive (h.cont n) (h.pos n) x)), fun ε hε => ?_⟩
  filter_upwards [h.gap _ _ (abs_nonneg x) he hr _ (half_pos hε)] with n hn
  have hh := hn x b le_rfl (abs_of_nonneg hb.1).ge ((abs_of_nonneg hb.1).trans_le hb.2)
  rw [relativeSlice, ← div_eq_inv_mul, div_lt_iff₀ (slice_positive (h.cont n) (h.pos n) b)]
  exact hh.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε)
    (slice_positive (h.cont n) (h.pos n) b))

theorem relative_bound :
    ∀ᶠ n in atTop, ∀ x, |x| ≤ b → |relativeSlice (L n) b x| ≤ 2 := by
  rcases hb.1.eq_or_lt with h0 | h0
  · refine Eventually.of_forall fun n x hx => ?_
    have he := hx.antisymm (h0.ge.trans (abs_nonneg x))
    rw [relativeSlice_eq (h.cont n) (h.pos n) he, abs_one]
    norm_num
  filter_upwards [h.gap _ _ (half_pos h0).le (half_lt_self h0) hr _ zero_lt_two]
    with n hn x hx
  have hp := slice_positive (h.cont n) (h.pos n)
  rw [relativeSlice, abs_of_pos (mul_pos (inv_pos.mpr (hp _)) (hp _)),
    ← div_eq_inv_mul, div_le_iff₀ (hp _)]
  rcases le_total |x| (b / 2) with hl | hl
  · exact hn x b hl (abs_of_nonneg hb.1).ge ((abs_of_nonneg hb.1).trans_le hb.2)
  have he := slice_nested (h.cont n) (h.pos n) (y := b) (x := x) (hx.trans (le_abs_self b))
  rw [abs_of_pos h0] at he
  apply (mul_le_mul_iff_right₀ h0).mp
  linarith only [mul_le_mul_of_nonneg_right hl (hp x).le, he]

variable [IsFiniteMeasure μ] (hu : ∀ᵐ x ∂μ.restrict unitInterval, |x| ≤ b)
include hu

theorem relative_integrated :
    Tendsto (fun n => ∫ x in unitInterval,
      |relativeSlice (L n) b x - shell b x| ∂μ) atTop (𝓝 0) := by
  refine integrated_error_zero (U := fun n => relativeSlice (L n) b)
    (V := fun _ => shell b) (B := fun _ => 2)
    (Eventually.of_forall fun n => (continuous_const.mul
      (continuous_slice (h.cont n))).aestronglyMeasurable)
    (Eventually.of_forall fun _ => (measurable_one.indicator
      (edge_measurable b)).aestronglyMeasurable) (integrable_const _) ?_ ?_ ?_
  · filter_upwards [h.relative_bound hb hr] with n hn
    exact hu.mono fun x hx => hn x hx
  · exact Eventually.of_forall fun _ => ae_of_all _ fun x => (shell_abs b x).trans one_le_two
  filter_upwards [hu] with x hx
  simpa only [sub_self] using (h.relative_limit hb hr hx).sub_const (shell b x)

theorem posterior_shell (ha : μ (unitInterval ∩ edge b) ≠ 0) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ g : ℝ → ℝ,
      AEStronglyMeasurable g (μ.restrict unitInterval) →
      (∀ᵐ x ∂μ.restrict unitInterval, |g x| ≤ 1) →
      |posteriorMean μ unitInterval g (slice (L n)) -
        (∫ x in unitInterval ∩ edge b, g x ∂μ) / μ.real (unitInterval ∩ edge b)| < ε := by
  intro ε hε
  have hp : 0 < μ.real (unitInterval ∩ edge b) :=
    ENNReal.toReal_pos ha (measure_ne_top _ _)
  have he := posteriorMean_uniform (μ := μ) (S := unitInterval)
    (U := fun n => relativeSlice (L n) b) (V := fun _ => shell b)
    (Eventually.of_forall fun n => (continuous_const.mul
      (continuous_slice (h.cont n))).integrableOn_Icc)
    (Eventually.of_forall fun _ => (integrable_const (1 : ℝ)).indicator (edge_measurable b))
    (Eventually.of_forall fun _ => ae_of_all _ (shell_nonneg b)) hp
    (Eventually.of_forall fun _ => (shell_integral μ b).ge) (h.relative_integrated hb hr hu) ε hε
  filter_upwards [he] with n hn g hg hbg
  have hx := hn g hg hbg
  rwa [shell_posterior, show relativeSlice (L n) b = fun x =>
    (slice (L n) b)⁻¹ * slice (L n) x from rfl, posteriorMean_scale
      (inv_ne_zero (slice_positive (h.cont n) (h.pos n) b).ne')] at hx

end RadialSelection
end Rati.SLT.ProductModel
