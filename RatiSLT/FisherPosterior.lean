/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherIntegral

/-! # A pathwise Bernstein–von Mises theorem

For scalar logistic probes, the posterior in Fisher coordinates
converges in total variation to the standard normal. The normal
approximation is uniform over all bounded measurable tests on one
record. The prior density need only be continuous at the truth.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Fisher
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w x y z r b c : ℝ}
variable {D : Design} {A : (n : ℕ) → Fin n → Bool} {n : ℕ}
  {g f : ℝ → ℝ}
open ProbabilityTheory

/-- The analytic requirements for the weight. For a prior take
a nonnegative function. Overall normalization is immaterial. -/
structure LocalPrior (f : ℝ → ℝ) (u : ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ M, ∀ x ∈ ProductModel.unitInterval, |f x| ≤ M
  continuousAt : ContinuousAt f u
  pos : 0 < f u

theorem LocalPrior.of_continuous (hf : Continuous f) (hp : 0 < f u) : LocalPrior f u := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hf.abs.continuousOn
  exact ⟨hf.measurable, ⟨_, fun _ hh => hx hh⟩, hf.continuousAt, hp⟩

theorem LocalPrior.flat (u : ℝ) : LocalPrior 1 u :=
  of_continuous continuous_const zero_lt_one

theorem target_integrable (b : ℝ) : Integrable (target b) := by
  have hi := LogScale.integrable_envelope (by norm_num : (0 : ℝ) < 1 / 2) 0
  have hh : Integrable (LogScale.kernel 0) :=
    hi.mono' (LogScale.continuous_kernel _).aestronglyMeasurable
      (ae_of_all _ fun z => LogScale.kernel_bound (by simp) z)
  exact hh.const_mul _

namespace Regular
variable (h : Regular D A u)
include h

theorem integrable (hf : LocalPrior f u) :
    ∀ᶠ n in atTop, Integrable (kernel (D n) (A n) u f) := by
  obtain ⟨M, hb⟩ := hf.bounded
  filter_upwards [h.envelope hb] with n hn
  exact ((LogScale.integrable_envelope curvature_pos 1).const_mul M).mono'
    (measurable_kernel _ _ _ hf.measurable).aestronglyMeasurable (ae_of_all _ hn)

theorem integrated (hf : LocalPrior f u) :
    Tendsto (fun n => ∫ z, |kernel (D n) (A n) u f z - target (f u) z|) atTop (𝓝 0) := by
  obtain ⟨M, hb⟩ := hf.bounded
  refine integrated_error_zero (V := fun _ => target (f u))
    (Eventually.of_forall fun n => (measurable_kernel _ _ _ hf.measurable).aestronglyMeasurable)
    (Eventually.of_forall fun _ => (target_integrable _).aestronglyMeasurable)
    ((LogScale.integrable_envelope curvature_pos 1).const_mul M)
    ((h.envelope hb).mono fun n hn => ae_of_all _ hn) ?_ ?_
  · exact Eventually.of_forall fun _ => ae_of_all _ fun z =>
      le_of_tendsto (h.kernel_limit hf.continuousAt z).abs
        ((h.envelope hb).mono fun _ hn => hn z)
  refine ae_of_all _ fun z => ?_
  simpa only [sub_self, target] using
    (h.kernel_limit hf.continuousAt z).sub_const (f u * LogScale.kernel 0 z)

theorem evidence (hf : LocalPrior f u) :
    Tendsto (fun n => ∫ z, kernel (D n) (A n) u f z) atTop (𝓝 (f u * Local.mass 0)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ (h.integrated hf)
  filter_upwards [h.integrable hf] with n hn
  rw [Real.norm_eq_abs, ← target_mass]
  exact integral_error_abs hn (target_integrable _)

theorem posterior (hf : LocalPrior f u) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ g : ℝ → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
      |posteriorMean volume ProductModel.unitInterval (g ∘ readout (D n) (A n) u)
        (fun x => f x * likelihood (D n) (A n) x) - ∫ z, g z ∂gaussianReal 0 1| < ε := by
  intro ε hε
  have ht := posteriorMean_uniform (μ := volume) (S := univ)
    (U := fun n => kernel (D n) (A n) u f) (V := fun _ => target (f u))
    (by simpa only [IntegrableOn, Measure.restrict_univ] using h.integrable hf)
    (Eventually.of_forall fun _ => (target_integrable _).integrableOn)
    (Eventually.of_forall fun _ => ae_of_all _ (target_nonneg hf.pos.le))
    (mul_pos hf.pos (Local.mass_pos 0))
    (Eventually.of_forall fun _ => by rw [setIntegral_univ, target_mass])
    (by simpa only [setIntegral_univ] using h.integrated hf) ε hε
  filter_upwards [h.positive, ht] with n hn hh g hg hb
  rw [posterior_kernel hn, ← posterior_target hf.pos]
  exact hh g hg.aestronglyMeasurable (ae_of_all _ hb)

theorem original_scale (hf : LocalPrior f u) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ g : ℝ → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
      |posteriorMean volume ProductModel.unitInterval g
        (fun x => f x * likelihood (D n) (A n) x) -
        ∫ z, g (point (D n) (A n) u z) ∂gaussianReal 0 1| < ε := by
  intro ε hε
  filter_upwards [h.positive, h.posterior hf ε hε] with n hn hh g hg hb
  have hc : Continuous (point (D n) (A n) u) := by unfold point; fun_prop
  have he := hh (g ∘ point (D n) (A n) u) (hg.comp hc.measurable) (fun _ => hb _)
  simpa only [Function.comp_def, point_readout hn] using he

end Regular
end Rati.SLT.DiscountProbe.Fisher
