/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GaussianCost
import RatiSLT.MovingReport
import RatiSLTExamples.SpeedDensity

/-!
# The posterior limit at zero with unknown critical speed

The speed prior is absolutely continuous with positive left density
at the critical endpoint. The posterior of every continuous unit cost
converges in distribution to the same Gaussian log-scale experiment,
independent of the rest of that density. The posterior second moment
has a genuinely random limit strictly between zero and the prior mean.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open MeasureTheory Set Filter LogScale ProbabilityTheory
open scoped Topology ENNReal NNReal

variable {μ : Measure ℝ} {a : ℝ} {p g : ℝ → ℝ}

theorem CriticalPrior.integral_limit (h : CriticalPrior μ a p) (hg : Continuous g)
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |g x| ≤ 1) (z : ℝ) :
    Tendsto (fun q : ℕ × ℝ => integralAt a p g q.1 q.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (p (1 / 2) * gaussianMass g z)) := by
  obtain ⟨M, hM⟩ := h.weight_bound
  have hz : ∀ᶠ y in 𝓝 z, |y| ≤ |z| + 1 :=
    (continuous_abs.tendsto z).eventually (ge_mem_nhds (show |z| < |z| + 1 by linarith))
  refine weighted_limit (A := fun q : ℕ × ℝ => localKernel q.1 q.2)
    (w := fun q => weight a p q.1) (M := M) hg hb (continuous_envelope _ _)
    (integrable_envelope curvature_pos (|z| + 1))
    (Eventually.of_forall fun _ => continuous_localKernel _ _) ?_
    (local_limit tendsto_fst tendsto_snd) ?_ (tendsto_fst.eventually hM) ?_
  · filter_upwards [tendsto_snd.eventually hz] with q hq using local_bound _ hq
  · refine Eventually.of_forall fun q => Measurable.indicator ?_ measurableSet_Iic
    exact h.measurable.comp (by unfold speedAt; fun_prop)
  · exact fun _ ht => (h.weight_limit ht).comp tendsto_fst

theorem CriticalPrior.report_limit (h : CriticalPrior μ a p) (hg : Continuous g)
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |g x| ≤ 1) (z : ℝ) :
    Tendsto (fun q : ℕ × ℝ => reportAt a p g q.1 q.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (LogScale.report g z)) := by
  have ht := (h.integral_limit hg hb z).div
    (h.integral_limit (g := fun _ => 1) continuous_const (fun _ _ => by simp) z)
    (mul_pos h.positive (denominator_pos z)).ne'
  rw [mul_div_mul_left _ _ h.positive.ne'] at ht
  exact ht

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ∀ n, Fin n → Ω → Bool}

omit [IsProbabilityMeasure P] in
private theorem critical_sample {n : ℕ} (h : IsProbeSample P (fun _ => 1) 0 (X n)) :
    IsProbeSample P (batch unitScale n) 0 (X n) := by
  refine ⟨fun i => ?_, h.indep⟩
  simpa only [mul_zero] using h.law i

theorem statistic_clt (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) :
    TendstoInDistribution (fun n ω => statistic n (fun i => X n i ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hp (n) : 0 ≤ unitScale n := by unfold unitScale decay; positivity
  refine score_clt_finite (by simp) (fun n => critical_sample (hX n)) hp
    (fun n _ => (abs_of_nonneg (hp n)).le) unitScale_zero ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn using (strength_critical_batch hn).symm

theorem statistic_tight (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ¬ |statistic n (fun i => X n i ω)| ≤ M} ≤ ENNReal.ofReal δ := by
  refine ⟨Real.sqrt (δ⁻¹ * (2 + 1)), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (measure_mono ?_).trans ((critical_sample (hX n)).score_bound hδ)
  intro ω hω hs
  apply hω
  change (statistic n (fun i => X n i ω)) ^ 2 ≤
    δ⁻¹ * (2 + strength (batch (decay (1 / 2)) n)) at hs
  rw [strength_critical_batch hn] at hs
  exact Real.abs_le_sqrt hs

variable [IsProbabilityMeasure μ]

theorem CriticalPrior.cost_limit (h : CriticalPrior μ a p)
    (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) (hg : Continuous g)
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1) :
    TendstoInDistribution
      (fun n ω => fullCost μ uniformReward g n (fun i => X n i ω))
      atTop (LogScale.report g) (fun _ => P) (gaussianReal 0 1) := by
  have hb' (x) (hx : x ∈ Icc (-1 : ℝ) 1) : |g x| ≤ 1 := by
    rw [abs_of_nonneg (hb x hx).1]
    exact (hb x hx).2
  refine moving_report_limit (statistic_clt hX) (statistic_tight hX) ?_ ?_
    (continuous_report hg hb') (h.report_limit hg hb')
  · intro n
    exact ((measurable_of_finite (fullCost μ uniformReward g n)).comp
      (Measurable.of_eval fun i => ((hX n).law i).measurable)).aemeasurable
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact fun _ => h.report_eq hn _ hg.measurable hb

theorem CriticalPrior.square_limit (h : CriticalPrior μ a p)
    (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) :
    TendstoInDistribution (fun n ω => squareCost μ n (fun i => X n i ω))
      atTop LogScale.square (fun _ => P) (gaussianReal 0 1) :=
  h.cost_limit hX (by fun_prop) square_le

theorem CriticalPrior.no_constant (h : CriticalPrior μ a p)
    (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) (c : ℝ) :
    ¬ TendstoInMeasure P (fun n ω => squareCost μ n (fun i => X n i ω))
      atTop (fun _ => c) :=
  no_constant_limit_of_tail continuous_square (square_lt_prior 0).ne
    LogScale.square_limit one_ne_zero (h.square_limit hX) c

end Rati.SLT.DiscountProbe.UnknownSpeed
