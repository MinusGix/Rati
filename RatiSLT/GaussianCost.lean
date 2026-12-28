/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GaussianDesign

/-!
# When the Gaussian posterior cost remains random

At true signal zero consider a cost g with f² ≤ g ≤ 1. If the prior
reaches every positive neighborhood of signal 1, sufficiently positive
observations push the posterior cost to 1. For a cost strictly below 1
on a set of positive prior mass, no finite observation can achieve 1.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {W Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
  {S T : Set W} {μ : Measure W} {g f : W → ℝ} {b : ℝ≥0}
  {P : Measure Ω} [IsProbabilityMeasure P]

private theorem kernel_integrable (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (b : ℝ≥0) (z : ℝ) :
    IntegrableOn (fun w => Real.exp (z * f w - b * f w ^ 2 / 2)) S μ := by
  refine integrableOn_exp_of_le hS hμ (M := |z|) (by fun_prop) fun w hw => ?_
  refine (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb w hw)

/-- An everywhere-positive likelihood cannot force unit cost unless
the prior already assigns unit cost almost everywhere. -/
theorem gaussianCost_lt_one (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hprior : posteriorMean μ S g (fun _ => 1) < 1) (b : ℝ≥0) (z : ℝ) :
    gaussianCost μ S g f 0 b z < 1 := by
  have hi := kernel_integrable hS hμ hf hb b z
  have hj := integrableOn_mul_exp hS hg hg' hi
  simp only [gaussianCost, sub_zero]
  refine lt_of_le_of_ne (posteriorMean_exp_mem hS hp hg hg' hi).2 fun he => ?_
  rw [posteriorMean, div_eq_iff (setIntegral_exp_pos hp hi).ne', one_mul] at he
  have heq : ∀ᵐ w ∂μ.restrict S, g w = 1 := by
    let F w := Real.exp (z * f w - b * f w ^ 2 / 2)
    have hn : 0 ≤ᵐ[μ.restrict S] fun w => F w - g w * F w := by
      filter_upwards [ae_restrict_mem hS] with w hw
      exact sub_nonneg.mpr (mul_le_of_le_one_left (Real.exp_pos _).le (hg' w hw).2)
    have h := (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub hj)).mp (by
      unfold F
      rw [integral_sub hi hj, he, sub_self])
    filter_upwards [h] with w hw
    have h' := sub_eq_zero.mp (show F w - g w * F w = 0 from hw)
    exact mul_right_cancel₀ (show F w ≠ 0 from (Real.exp_pos _).ne')
      (by rw [one_mul]; exact h'.symm : g w * F w = 1 * F w)
  simp only [posteriorMean, mul_one] at hprior
  rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, div_self (ENNReal.toReal_pos hp.ne' hμ).ne'] at hprior
  exact lt_irrefl _ hprior

private theorem cost_lower_at (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hfg : ∀ w ∈ S, f w ^ 2 ≤ g w)
    {z q r c : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : c < q ^ 2)
    (hT : MeasurableSet T) (hTS : T ⊆ S) (hT' : ∀ w ∈ T, r ≤ f w)
    (hdom : μ.real S * Real.exp (z * q) <
      (q ^ 2 - c) * (μ.real T * Real.exp (z * r - b / 2))) :
    c < gaussianCost μ S g f 0 b z := by
  let F (w : W) := Real.exp (z * f w - b * f w ^ 2 / 2)
  have hi := kernel_integrable hS hμ hf hb b z
  have hj := integrableOn_mul_exp hS hg hg' hi
  have hfin : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  have hfin' : IsFiniteMeasure (μ.restrict T) :=
    ⟨by simpa using (measure_mono hTS).trans_lt hμ.lt_top⟩
  have hlow : μ.real T * Real.exp (z * r - b / 2) ≤ ∫ w in S, F w ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrable_const _) (hi.mono_set hTS) hT ?_).trans
      (setIntegral_mono_set hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall hTS))
    intro w hw
    apply Real.exp_le_exp.mpr
    refine sub_le_sub (mul_le_mul_of_nonneg_left (hT' w hw) hz) ?_
    have hs : f w ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hb w (hTS hw)) 2
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hs) (by norm_num)
  have hhigh : q ^ 2 * (∫ w in S, F w ∂μ) ≤
      (∫ w in S, g w * F w ∂μ) + μ.real S * Real.exp (z * q) := by
    have hk := integrable_const (μ := μ.restrict S) (Real.exp (z * q))
    rw [← integral_const_mul, ← smul_eq_mul, ← setIntegral_const, ← integral_add hj hk]
    refine setIntegral_mono_on (hi.const_mul _) (hj.add hk) hS fun w hw => ?_
    have hpos := Real.exp_pos (z * f w - b * f w ^ 2 / 2)
    rcases le_total q (f w) with h | h
    · exact (mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ hq h 2).trans (hfg w hw)) hpos.le).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hsq : q ^ 2 ≤ 1 := by nlinarith
      refine (mul_le_of_le_one_left hpos.le hsq).trans
        (le_add_of_nonneg_of_le (mul_nonneg (hg' w hw).1 hpos.le) ?_)
      exact Real.exp_le_exp.mpr ((sub_le_self _ (by positivity)).trans
        (mul_le_mul_of_nonneg_left h hz))
  have hlt := hdom.trans_le (mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hc.le))
  simp only [gaussianCost, posteriorMean, sub_zero]
  apply (lt_div_iff₀ (setIntegral_exp_pos hp hi)).mpr
  unfold F at hlt hhigh
  linarith only [hlt, hhigh]

theorem gaussianCost_tendsto_one (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hfg : ∀ w ∈ S, f w ^ 2 ≤ g w)
    (htail : ∀ r < (1 : ℝ), ∃ T ⊆ S, MeasurableSet T ∧ 0 < μ T ∧ ∀ w ∈ T, r ≤ f w)
    (b : ℝ≥0) :
    Tendsto (gaussianCost μ S g f 0 b) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨q, hq, hq'⟩ := exists_between
      (show max 0 ((c + 1) / 2) < (1 : ℝ) by simp [show (c+1)/2 < 1 by linarith])
    have hq₀ := (le_max_left _ _).trans hq.le
    have hq₂ : c < q ^ 2 := by nlinarith [(le_max_right _ _).trans_lt hq, sq_nonneg (q - 1)]
    obtain ⟨r, hqr, hr⟩ := exists_between hq'
    obtain ⟨T, hTS, hT, hpos, ht⟩ := htail r hr
    have hpos' : 0 < μ.real T :=
      ENNReal.toReal_pos hpos.ne' ((measure_mono hTS).trans_lt hμ.lt_top).ne
    have hlin : Tendsto (fun z : ℝ => z * (r - q) - b / 2) atTop atTop := by
      refine tendsto_atTop.mpr fun x => ?_
      filter_upwards [eventually_ge_atTop ((x + b / 2) / (r - q))] with z hz
      exact le_sub_iff_add_le.mpr ((div_le_iff₀ (sub_pos.mpr hqr)).mp hz)
    have he : Tendsto (fun z : ℝ =>
        (q ^ 2 - c) * μ.real T * Real.exp (z * (r - q) - b / 2)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp hlin).const_mul_atTop
        (mul_pos (sub_pos.mpr hq₂) hpos')
    filter_upwards [eventually_ge_atTop 0, he.eventually (eventually_gt_atTop (μ.real S))]
      with z hz h
    refine cost_lower_at hS hμ hp hg hg' hf hb hfg hz hq₀ hq'.le hq₂ hT hTS ht ?_
    have h' := mul_lt_mul_of_pos_right h (Real.exp_pos (z * q))
    rwa [mul_assoc (_ * μ.real T), ← Real.exp_add,
      show z * (r - q) - b / 2 + z * q = z * r - b / 2 by ring, mul_assoc] at h'
  · intro c hc
    refine Eventually.of_forall fun z => lt_of_le_of_lt ?_ hc
    simp only [gaussianCost, sub_zero]
    exact (posteriorMean_exp_mem hS hp hg hg' (kernel_integrable hS hμ hf hb b z)).2

/-- A continuous cost with this tail behavior cannot give a deterministic
limit for positive Gaussian variance. -/
theorem no_constant_limit_of_tail {r : ℝ} {Z : ℝ → ℝ} {C : ℕ → Ω → ℝ}
    (hZ : Continuous Z) (hz : Z 0 ≠ r) (ht : Tendsto Z atTop (𝓝 r))
    (hb : b ≠ 0)
    (hC : TendstoInDistribution C atTop Z (fun _ => P) (gaussianReal 0 b)) (c : ℝ) :
    ¬ TendstoInMeasure P C atTop (fun _ => c) := by
  intro hc
  have he := tendstoInDistribution_unique C hC
    (hc.tendstoInDistribution_of_aemeasurable hC.forall_aemeasurable aemeasurable_const)
  have hae : ∀ᵐ z ∂(gaussianReal 0 b).map Z, z = c := by
    rw [he]
    exact (ae_map_iff aemeasurable_const (measurableSet_singleton c)).mpr
      (Eventually.of_forall fun _ => rfl)
  have hvol : Z =ᵐ[volume] fun _ => c :=
    (gaussianReal_absolutelyContinuous' 0 hb).ae_le (ae_of_ae_map hZ.measurable.aemeasurable hae)
  have hconst := (Continuous.ae_eq_iff_eq volume hZ continuous_const).mp hvol
  rw [hconst] at ht hz
  exact hz (tendsto_nhds_unique tendsto_const_nhds ht)

theorem no_constant_limit {Z : ℝ → ℝ} {C : ℕ → Ω → ℝ}
    (hZ : Continuous Z) (hz : Z 0 < 1) (ht : Tendsto Z atTop (𝓝 1))
    (hb : b ≠ 0)
    (hC : TendstoInDistribution C atTop Z (fun _ => P) (gaussianReal 0 b)) (c : ℝ) :
    ¬ TendstoInMeasure P C atTop (fun _ => c) :=
  no_constant_limit_of_tail hZ hz.ne ht hb hC c

end Rati.SLT.DiscountProbe
