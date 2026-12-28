/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WeakDesign
import RatiSLT.ProbeInformation

/-!
# The limiting posterior at finite strength

The reference experiment has a single real observation z. At the true
signal u it is centered Gaussian with variance b. At signal v it has
mean b(v-u) and variance b. Its likelihood relative to u is
exp(z(v-u) - b(v-u)²/2). The approximation below is uniform in both
the observed data and the choice of bounded cost.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {W ι Ω : Type*} [MeasurableSpace W] [Fintype ι] [MeasurableSpace Ω]
  {S : Set W} {μ : Measure W} {g f : W → ℝ} {d : ι → ℝ} {r u v : ℝ} {b : ℝ≥0}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Posterior mean in the Gaussian experiment, centered at the truth. -/
def gaussianCost (μ : Measure W) (S : Set W) (g f : W → ℝ) (u : ℝ) (b : ℝ≥0) (z : ℝ) :=
  posteriorMean μ S g fun w => Real.exp (z * (f w - u) - b * (f w - u) ^ 2 / 2)

private theorem gap_bound (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |v - u| ≤ 2 :=
  (abs_sub _ _).trans (by linarith)

private theorem exponent_bound (hu : |u| ≤ 1) (hv : |v| ≤ 1) (b : ℝ≥0) (z : ℝ) :
    z * (v - u) - b * (v - u) ^ 2 / 2 ≤ |z| * 2 := by
  refine (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (gap_bound hu hv) (abs_nonneg _)

theorem gaussianCost_continuous (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hu : |u| ≤ 1) (b : ℝ≥0) :
    Continuous (gaussianCost μ S g f u b) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun t => Real.exp (2 * (|t - z| * 2)) - 1) (𝓝 z) (𝓝 0) := by
    have hc : Continuous (fun t => Real.exp (2 * (|t - z| * 2)) - 1) := by fun_prop
    simpa using hc.tendsto z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) fun t => ?_
  rw [Real.norm_eq_abs]
  unfold gaussianCost
  refine posteriorMean_exp_stability hS hμ hp hg hg' (by fun_prop) (by fun_prop)
    (fun w hw => exponent_bound hu (hb w hw) b z) (by positivity) ?_
  intro w hw
  rw [sub_sub_sub_cancel_right, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (gap_bound hu (hb w hw)) (abs_nonneg _)

/-- Compare the exact log likelihood with the quadratic having coefficient b. -/
theorem divergence_gaussian_error (hd : ∀ i, |d i| ≤ r) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (b : ℝ≥0) :
    |b * (v - u) ^ 2 / 2 - divergence d u v| ≤
      2 * (|strength d - b| + r ^ 2 * strength d) := by
  have hz : (v - u) ^ 2 ≤ 4 := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) (gap_bound hu hv) 2
  refine (abs_sub_le _ (strength d * (v - u) ^ 2 / 2) _).trans ?_
  rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_sub_comm (b : ℝ),
    abs_of_nonneg (sq_nonneg (v - u)), abs_of_pos (by norm_num : (0:ℝ) < 2), mul_add]
  have hB := strength_nonneg d
  refine add_le_add ?_ ((divergence_quadratic_error hd hu hv).trans ?_)
  · linarith only [mul_le_mul_of_nonneg_left hz (abs_nonneg (strength d - b))]
  · linarith only [mul_le_mul_of_nonneg_left hz (mul_nonneg (sq_nonneg r) hB)]

theorem designCost_gaussian_error (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hu : |u| ≤ 1)
    (hd : ∀ i, |d i| ≤ r) (b : ℝ≥0) (x : ι → Bool) :
    |designCost μ S g f d x - gaussianCost μ S g f u b (score d u x)| ≤
      Real.exp (2 * (2 * (|strength d - b| + r ^ 2 * strength d))) - 1 := by
  have hB := strength_nonneg d
  rw [designCost_eq_exp _ _ _ _ _ _ u, gaussianCost]
  refine posteriorMean_exp_stability hS hμ hp hg hg'
    ((measurable_const.mul (hf.sub_const u)).sub (measurable_divergence hf d u))
    (by fun_prop) (fun w hw => exponent_bound hu (hb w hw) b (score d u x))
    (by positivity) ?_
  intro w hw
  rw [sub_sub_sub_cancel_left]
  exact divergence_gaussian_error hd hu (hb w hw) b

variable {D : (n : ℕ) → Fin n → ℝ} {Y : (n : ℕ) → Fin n → Ω → Bool} {R : ℕ → ℝ}

/-- Convergence in law of the *actual* posterior mean of a bounded
measurable cost. The signal f may be singular or many-to-one. -/
theorem designCost_gaussian_limit (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hu : |u| ≤ 1)
    (hx : ∀ n, IsProbeSample P (D n) u (Y n)) (hR : ∀ n, 0 ≤ R n)
    (hd : ∀ n i, |D n i| ≤ R n) (hr : Tendsto R atTop (𝓝 0))
    (hB : Tendsto (fun n => strength (D n)) atTop (𝓝 (b : ℝ))) :
    TendstoInDistribution (fun n ω => designCost μ S g f (D n) (fun i => Y n i ω))
      atTop (gaussianCost μ S g f u b) (fun _ => P) (gaussianReal 0 b) := by
  have hZ := (score_clt_finite hu hx hR hd hr hB).continuous_comp
    (gaussianCost_continuous hS hμ hp hg hg' hf hb hu b)
  have hm (n : ℕ) :
      Measurable (fun ω => designCost μ S g f (D n) (fun i => Y n i ω)) :=
    (measurable_of_finite (designCost μ S g f (D n))).comp
      (Measurable.of_eval fun i => ((hx n).law i).measurable)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hZ ?_ (fun n => (hm n).aemeasurable)
  refine tendstoInMeasure_of_tendsto_ae
    (fun n => ((hm n).aemeasurable.sub (hZ.forall_aemeasurable n)).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  have ht := ((((hB.sub_const (b : ℝ)).abs.add ((hr.pow 2).mul hB)).const_mul 2).const_mul
    2).rexp.sub_const 1
  norm_num at ht
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) fun n => ?_
  rw [Real.norm_eq_abs]
  exact designCost_gaussian_error hS hμ hp hg hg' hf hb hu (hd n) b (fun i => Y n i ω)

end Rati.SLT.DiscountProbe
