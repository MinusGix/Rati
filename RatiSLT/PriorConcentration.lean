/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InversePrior

/-! # Quadratic loss and concentration for a general reward prior

Only mass in the admissible interval matters. A prior concentrated at
zero has zero loss even for an uninformative likelihood.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {a b : ℝ} {K : ℕ → ℝ → ℝ}

def OffZero (μ : Measure ℝ) : Prop := μ (unitInterval \ {0}) ≠ 0

def priorCost (μ : Measure ℝ) (F : ℝ → ℝ) := posteriorMean μ unitInterval (fun x => x ^ 2) F

theorem OffZero.mass (ho : OffZero μ) : μ unitInterval ≠ 0 :=
  ne_of_gt ((pos_iff_ne_zero.mpr ho).trans_le (measure_mono sdiff_subset))

theorem offZero_of_finite (hμ : μ unitInterval ≠ 0) (hf : inverseMass μ ≠ ∞) : OffZero μ := by
  rwa [OffZero, measure_sdiff_null (no_atom_at_zero_of_finite hf)]

theorem priorCost_point (ho : ¬OffZero μ) (F : ℝ → ℝ) : priorCost μ F = 0 := by
  have hh : ∀ᵐ x ∂μ.restrict unitInterval, x = 0 := by
    rw [ae_iff, Measure.restrict_apply (by measurability)]
    have he : {x : ℝ | ¬x = 0} ∩ unitInterval = unitInterval \ {0} := by
      ext; simp [and_comm]
    exact he ▸ (not_ne_iff.mp ho)
  have he : (fun x => x ^ 2 * F x) =ᵐ[μ.restrict unitInterval] 0 := by
    filter_upwards [hh] with x hx
    simp [hx]
  simp only [priorCost, posteriorMean, integral_congr_ae he, Pi.zero_apply, integral_zero, zero_div]

variable [IsFiniteMeasure μ]

theorem prior_mass_pos (hμ : μ unitInterval ≠ 0) (hc : Continuous F) (hp : ∀ x, 0 < F x) :
    0 < ∫ x in unitInterval, F x ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => (hp x).le) hc.integrableOn_Icc]
  have he : Function.support F = univ := Set.eq_univ_of_forall fun x => (hp x).ne'
  simpa [he] using pos_iff_ne_zero.mpr hμ

theorem OffZero.integral_pos (ho : OffZero μ) (hg : Continuous g)
    (hn : ∀ x, 0 ≤ g x) (hp : ∀ x ≠ 0, 0 < g x) :
    0 < ∫ x in unitInterval, g x ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn) hg.integrableOn_Icc]
  exact (pos_iff_ne_zero.mpr ho).trans_le (measure_mono fun x hx => ⟨(hp _ hx.2).ne', hx.1⟩)

theorem OffZero.abs_pos (ho : OffZero μ) : 0 < ∫ x in unitInterval, |x| ∂μ :=
  ho.integral_pos continuous_abs abs_nonneg fun _ hx => _root_.abs_pos.mpr hx

theorem OffZero.sq_pos (ho : OffZero μ) : 0 < ∫ x in unitInterval, x ^ 2 ∂μ :=
  ho.integral_pos (by fun_prop) (fun x => sq_nonneg x) fun _ hx => sq_pos_of_ne_zero hx

theorem prior_gap (hμ : μ unitInterval ≠ 0) (hc : Continuous F) (hp : ∀ x, 0 < F x)
    (hg : Continuous g) :
    (posteriorMean μ unitInterval g F - g 0) * (∫ x in unitInterval, F x ∂μ) =
      ∫ x in unitInterval, (g x - g 0) * F x ∂μ := by
  have hi : IntegrableOn (fun x => g x * F x) unitInterval μ := (hg.mul hc).integrableOn_Icc
  have hj : IntegrableOn F unitInterval μ := hc.integrableOn_Icc
  rw [sub_mul, posteriorMean, div_mul_cancel₀ _ (prior_mass_pos hμ hc hp).ne']
  simp only [sub_mul, integral_sub hi (hj.const_mul _), integral_const_mul]

theorem prior_approximation (hμ : μ unitInterval ≠ 0) (hc : Continuous F)
    (hp : ∀ x, 0 < F x) (hg : Continuous g)
    (hb : ∀ x ∈ unitInterval, |g x - g 0| ≤ a + b * x ^ 2) :
    |posteriorMean μ unitInterval g F - g 0| ≤ a + b * priorCost μ F := by
  have hm := prior_mass_pos hμ hc hp
  rw [← mul_le_mul_iff_left₀ hm, ← abs_of_pos hm, ← abs_mul, prior_gap hμ hc hp hg,
    abs_of_pos hm, add_mul, mul_assoc, priorCost, posteriorMean, div_mul_cancel₀ _ hm.ne']
  have hi : IntegrableOn F unitInterval μ := hc.integrableOn_Icc
  have hj : IntegrableOn (fun x => x ^ 2 * F x) unitInterval μ :=
    Continuous.integrableOn_Icc (by fun_prop)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul _) (hj.const_mul _)]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
    (Continuous.integrableOn_Icc (by fun_prop)) ((hi.const_mul a).add (hj.const_mul b))
    measurableSet_Icc fun x hx => ?_)
  rw [abs_mul, abs_of_pos (hp _)]
  exact (mul_le_mul_of_nonneg_right (hb _ hx) (hp _).le).trans_eq (by ring)

theorem prior_payoff_limit (hμ : μ unitInterval ≠ 0)
    (hc : ∀ n, Continuous (K n)) (hp : ∀ n x, 0 < K n x)
    (hs : Tendsto (fun n => priorCost μ (K n)) atTop (𝓝 0)) (hg : Continuous g) :
    Tendsto (fun n => posteriorMean μ unitInterval g (K n)) atTop (𝓝 (g 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨C, _, hu⟩ := quadratic_majorant hg (half_pos he)
  have hh := hs.const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos he))] with n hn
  rw [Real.dist_eq]
  exact (prior_approximation hμ (hc n) (hp n) hg hu).trans_lt (by linarith only [hn])

end Rati.SLT.ProductModel
