/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Uniform
import RatiSLT.Stability

/-!
# A posterior loss bound linear in the fluctuation

Taking an expectation of the usual two-sided Laplace comparison would
require exponential moments of the random error. Instead, tilt by half
the negative exponent in the upper likelihood bound. This controls the
posterior exponential moment of the loss and gives an affine bound for
the posterior mean. No weighted sublevel law is needed here.
-/

noncomputable section
namespace Rati.SLT

open SingularLearningTheory MeasureTheory Filter
open scoped ENNReal

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {K F g : W → ℝ} {l m c C D t M : ℝ}

theorem LikelihoodBounds.integrable (h : LikelihoodBounds S K F c C D t)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hF : Measurable F)
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (hc : 0 < c) (ht : 0 ≤ t) :
    IntegrableOn F S μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  refine (integrable_const (μ := μ.restrict S) (Real.exp D)).mono' hF.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with w hw
  obtain ⟨hl, hu⟩ := h w hw
  rw [Real.norm_eq_abs, abs_of_pos ((Real.exp_pos _).trans_le hl)]
  exact hu.trans (Real.exp_le_exp.mpr
    (sub_le_self _ (mul_nonneg ht (mul_nonneg hc.le (h₀ w hw)))))

private theorem kernel_integrable (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hc : 0 < c) (ht : 0 ≤ t) :
    IntegrableOn (fun w => Real.exp (-(t * (c * K w)))) S μ :=
  integrableOn_exp_of_le hS hμ (by fun_prop)
    (M := 0) (fun w hw => neg_nonpos.mpr (mul_nonneg ht (mul_nonneg hc.le (h₀ w hw))))

omit [MeasurableSpace W] in
private theorem tilt_pointwise (h : LikelihoodBounds S K F c C D t)
    (hg : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ M + Real.exp (t * (c / 2 * K w) - 2 * D))
    (w : W) (hw : w ∈ S) :
    0 ≤ g w * F w ∧
    g w * F w ≤ M * F w + Real.exp (-D) * Real.exp (-(t * (c / 2 * K w))) := by
  have hn := (Real.exp_pos _).le.trans (h w hw).1
  refine ⟨mul_nonneg (hg w hw).1 hn, (mul_le_mul_of_nonneg_right (hg w hw).2 hn).trans ?_⟩
  rw [add_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (h w hw).2 (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem tilt_integral (h : LikelihoodBounds S K F c C D t) (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hc : 0 < c) (ht : 0 ≤ t) (hF : Measurable F) (hg : Measurable g)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ M + Real.exp (t * (c / 2 * K w) - 2 * D)) :
    (∫ w in S, g w * F w ∂μ) ≤ M * (∫ w in S, F w ∂μ) +
      Real.exp (-D) * laplaceIntegral μ S (fun w => c / 2 * K w) t := by
  have hi := (h.integrable hS hμ hF h₀ hc ht).const_mul M
  have hj := (kernel_integrable hS hμ hK h₀ (half_pos hc) ht).const_mul (Real.exp (-D))
  have hk := hi.add hj
  have hi' : IntegrableOn (fun w => g w * F w) S μ := by
    refine hk.mono' (hg.mul hF).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (tilt_pointwise h hb w hw).1]
    exact (tilt_pointwise h hb w hw).2
  unfold laplaceIntegral
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  exact setIntegral_mono_on hi' hk hS fun w hw => (tilt_pointwise h hb w hw).2

/-- A uniform envelope for all measurable costs dominated by a shifted
exponential of the loss. The constant is independent of both D and M. -/
theorem uniform_posterior_envelope (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hc : 0 < c) (hC : 0 < C) :
    ∃ A > (0 : ℝ), ∀ t ≥ (2 : ℝ), ∀ D M : ℝ, ∀ F g : W → ℝ,
      Measurable F → Measurable g → LikelihoodBounds S K F c C D t →
      (∀ w ∈ S, 0 ≤ g w ∧ g w ≤ M + Real.exp (t * (c / 2 * K w) - 2 * D)) →
      posteriorMean μ S g F ≤ M + A := by
  have bounds (k : ℝ) (hk : 0 < k) :=
    uniform_laplace_bounds
      (h.mul_unit (u := fun _ => k) h₀ hk hk (fun _ _ => ⟨le_rfl, le_rfl⟩))
      hS hμ (measurable_const.mul hK) (fun w hw => mul_nonneg hk.le (h₀ w hw))
  obtain ⟨a, ha, _, _, hl⟩ := bounds C hC
  obtain ⟨_, _, b, hb, hu⟩ := bounds (c / 2) (half_pos hc)
  refine ⟨b / a, by positivity, fun t ht D M F g hF hg hL hcost => ?_⟩
  have ht' : 0 ≤ t := by linarith
  have hi := (kernel_integrable hS hμ hK h₀ hC ht').const_mul (Real.exp (-D))
  have hd := setIntegral_mono_on hi (hL.integrable hS hμ hF h₀ hc ht') hS
    (fun w hw => by rw [← Real.exp_add, ← sub_eq_add_neg]; exact (hL w hw).1)
  rw [integral_const_mul] at hd
  have hd' := (mul_le_mul_of_nonneg_left (hl t ht).1 (Real.exp_pos (-D)).le).trans hd
  have hs : 0 < laplaceScale l m t := laplaceScale_pos (by linarith)
  have hp := lt_of_lt_of_le (by positivity) hd'
  rw [posteriorMean, div_le_iff₀ hp, add_mul]
  refine (tilt_integral hL hS hμ hK h₀ hc ht' hF hg hcost).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (hu t ht).2 (Real.exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd' (div_pos hb ha).le)
  field_simp

/-- A deterministic mean loss bound. D is allowed to depend on the data.
Only its first moment is needed to average this bound over samples. -/
theorem uniform_posterior_loss (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hc : 0 < c) (hC : 0 < C) :
    ∃ A > (0 : ℝ), ∀ t ≥ (2 : ℝ), ∀ D : ℝ, ∀ F : W → ℝ,
      Measurable F → LikelihoodBounds S K F c C D t →
      (t * (c / 2)) * posteriorMean μ S K F ≤ 2 * D + A := by
  obtain ⟨A, hA, hb⟩ := uniform_posterior_envelope h hS hμ hK h₀ hc hC
  refine ⟨A, hA, fun t ht D F hF hL => ?_⟩
  have hcost (w : W) (hw : w ∈ S) :
      0 ≤ t * (c / 2) * K w ∧
      t * (c / 2) * K w ≤ 2 * D + Real.exp (t * (c / 2 * K w) - 2 * D) := by
    refine ⟨mul_nonneg (mul_nonneg (by linarith) (half_pos hc).le) (h₀ w hw), ?_⟩
    linarith only [Real.add_one_le_exp (t * (c / 2 * K w) - 2 * D)]
  have he := hb t ht D (2 * D) F _ hF (measurable_const.mul hK) hL hcost
  simpa only [posteriorMean, Pi.mul_apply, mul_assoc, integral_const_mul, mul_div_assoc] using he

/-- Centering by 2D keeps the exponential moment uniformly bounded. -/
theorem uniform_posterior_exp_loss (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hc : 0 < c) (hC : 0 < C) :
    ∃ A > (0 : ℝ), ∀ t ≥ (2 : ℝ), ∀ D : ℝ, ∀ F : W → ℝ,
      Measurable F → LikelihoodBounds S K F c C D t →
      posteriorMean μ S (fun w => Real.exp (t * (c / 2 * K w) - 2 * D)) F ≤ A := by
  obtain ⟨A, hA, hb⟩ := uniform_posterior_envelope h hS hμ hK h₀ hc hC
  refine ⟨A, hA, fun t ht D F hF hL => ?_⟩
  simpa only [zero_add] using hb t ht D 0 F
    (fun w => Real.exp (t * (c / 2 * K w) - 2 * D)) hF (by fun_prop) hL
    (fun _ _ => ⟨(Real.exp_pos _).le, by rw [zero_add]⟩)

end Rati.SLT
