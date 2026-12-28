/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Stability
import RatiSLT.ProbeDesign

/-!
# A vanishing experiment

If the sum of squared multipliers goes to zero, all bounded posterior
costs approach their prior values simultaneously. This also covers
signals with no analytic structure and priors with atoms.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory Filter
open scoped ENNReal Topology

variable {W Ω ι : Type*} [MeasurableSpace W] [MeasurableSpace Ω] [Fintype ι]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure W} {S : Set W}
  {g f : W → ℝ} {u : ℝ} {d : ι → ℝ} {X : ι → Ω → Bool}

theorem measurable_divergence (hf : Measurable f) (d : ι → ℝ) (u : ℝ) :
    Measurable fun w => divergence d u (f w) := by
  unfold divergence
  apply Finset.measurable_fun_sum
  intro i _
  simp_rw [kl_choice_eq]
  fun_prop

theorem designCost_eq_exp (μ : Measure W) (S : Set W) (g f : W → ℝ) (d : ι → ℝ)
    (x : ι → Bool) (u : ℝ) :
    designCost μ S g f d x = posteriorMean μ S g
      (fun w => Real.exp (score d u x * (f w - u) - divergence d u (f w))) := by
  simp_rw [← likelihood_ratio, div_eq_inv_mul]
  exact (posteriorMean_scale (inv_ne_zero (likelihood_pos d x u).ne')).symm

theorem logRatio_bound (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1)
    {v : ℝ} (hv : |v| ≤ 1) (x : ι → Bool) :
    |score d u x * (v - u) - divergence d u v| ≤ 2 * |score d u x| + 2 * strength d := by
  have hB := strength_nonneg d
  obtain ⟨hl, hr⟩ := divergence_bounds hd hu (hv)
  have hk := curvature_pos
  have hz : |v - u| ≤ 2 := (abs_sub _ _).trans (by linarith [hv])
  have hs : (v - u) ^ 2 ≤ 4 := by
    simpa [sq_abs, show (2:ℝ)^2 = 4 by norm_num] using (pow_le_pow_left₀ (abs_nonneg _) hz 2)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  · rw [abs_of_nonneg ((show 0 ≤ curvature * strength d * (v - u) ^ 2 by positivity).trans hl)]
    exact hr.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hB])

/-- Total strength zero gives exact equality for every data set. -/
theorem designCost_prior_bound (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (hu : |u| ≤ 1) (x : ι → Bool) :
    |designCost μ S g f d x - posteriorMean μ S g (fun _ => 1)| ≤
      Real.exp (2 * (2 * |score d u x| + 2 * strength d)) - 1 := by
  have hB := strength_nonneg d
  rw [designCost_eq_exp _ _ _ _ _ _ u]
  nth_rw 1 [← Real.exp_zero]
  refine posteriorMean_exp_stability (δ := 2 * |score d u x| + 2 * strength d)
    hS hμ hp hg hg'
    ((measurable_const.mul (hf.sub_const _)).sub (measurable_divergence hf d u))
    measurable_const (M := 0) (fun _ _ => le_rfl) (by positivity) ?_
  intro w hw
  rw [sub_zero]
  exact logRatio_bound hd hu (hb w hw) x

/-- The bound holds for the outer probability of a deviation for *any*
cost in [0,1]. In particular it holds for total variation. -/
theorem IsProbeSample.uniform_prior_tail
    (hx : IsProbeSample P d u X) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (hu : |u| ≤ 1) {ε : ℝ} (hε : 0 < ε) (hB : strength d ≤ Real.log (ε + 1) / 8) :
    P.real {ω | ∃ g : W → ℝ, Measurable g ∧ (∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1) ∧
      ε ≤ |designCost μ S g f d (fun i => X i ω) - posteriorMean μ S g (fun _ => 1)|} ≤
        strength d / (Real.log (ε + 1) / 8) ^ 2 := by
  have hlog := Real.log_pos (show 1 < ε + 1 by linarith)
  refine (measureReal_mono ?_).trans (hx.score_tail (by positivity))
  rintro ω ⟨g, hg, hg', hbad⟩
  change _ ≤ score d u (fun i => X i ω) ^ 2
  have he := hbad.trans (designCost_prior_bound hS hμ hp hg hg' hf hb hd hu _)
  have he' : Real.log (ε + 1) ≤ 2 * (2 * |score d u (fun i => X i ω)| + 2 * strength d) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact le_sub_iff_add_le.mp he
  rw [← sq_abs (score d u _)]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [he', hB]) _

variable {D : (n : ℕ) → Fin n → ℝ} {Y : (n : ℕ) → Fin n → Ω → Bool}

/-- The entire posterior approaches the prior in probability. -/
theorem uniform_prior_limit (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hu : |u| ≤ 1)
    (hd : ∀ n i, |D n i| ≤ 1) (hx : ∀ n, IsProbeSample P (D n) u (Y n))
    (hB : Tendsto (fun n => strength (D n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P.real {ω | ∃ g : W → ℝ, Measurable g ∧
      (∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1) ∧
      ε ≤ |designCost μ S g f (D n) (fun i => Y n i ω) - posteriorMean μ S g (fun _ => 1)|})
      atTop (𝓝 0) := by
  have hupp := hB.div_const ((Real.log (ε + 1) / 8) ^ 2)
  rw [zero_div] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  have ht : 0 < Real.log (ε + 1) / 8 := div_pos (Real.log_pos (by linarith)) (by norm_num)
  filter_upwards [hB.eventually (gt_mem_nhds ht)] with n hn
  exact (hx n).uniform_prior_tail hS hμ hp hf hb (hd n) hu hε hn.le

theorem designCost_prior_limit (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hu : |u| ≤ 1)
    (hd : ∀ n i, |D n i| ≤ 1) (hx : ∀ n, IsProbeSample P (D n) u (Y n))
    (hB : Tendsto (fun n => strength (D n)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => designCost μ S g f (D n) (fun i => Y n i ω))
      atTop (fun _ => posteriorMean μ S g (fun _ => 1)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [Real.norm_eq_abs]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (uniform_prior_limit hS hμ hp hf hb hu hd hx hB hε)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  exact Eventually.of_forall fun n => measureReal_mono fun _ h => ⟨g, hg, hg', h⟩

end Rati.SLT.DiscountProbe
