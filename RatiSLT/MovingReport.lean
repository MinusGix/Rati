/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Varying reports of a tight real statistic

A deterministic limit along simultaneous perturbations of the sample
size and the statistic suffices for convergence in law. The report need
only represent the actual output for sufficiently large sample sizes.
-/

noncomputable section
namespace Rati.SLT

open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {Y Z : ℕ → Ω → ℝ} {X : Ω' → ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

theorem moving_report_limit
    (hZ : TendstoInDistribution Z atTop X (fun _ => P) Q)
    (ht : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ¬ |Z n ω| ≤ M} ≤ ENNReal.ofReal δ)
    (hY : ∀ n, AEMeasurable (Y n) P)
    (he : ∀ᶠ n in atTop, ∀ ω, Y n ω = f n (Z n ω))
    (hg : Continuous g)
    (hf : ∀ z, Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (g z))) :
    TendstoInDistribution Y atTop (g ∘ X) (fun _ => P) Q := by
  have hl : TendstoLocallyUniformly f g atTop := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun z => ?_
    exact (((hg.tendsto z).comp tendsto_snd).prodMk_nhds (hf z)).mono_right
      (nhds_le_uniformity _)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (hZ.continuous_comp hg) ?_ hY
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le measureReal_nonneg, fun b hb => ?_⟩
  obtain ⟨M, hM⟩ := ht (b / 2) (half_pos hb)
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hl _ (isCompact_Icc (a := -M) (b := M))
  filter_upwards [he, hM, Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n he' hb' hu'
  refine lt_of_le_of_lt ?_ (half_lt_self hb)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (half_pos hb).le] at hb'
  refine (measureReal_mono ?_).trans hb'
  intro ω hω h
  have hc := hu' (Z n ω) (abs_le.mp h)
  rw [dist_comm, dist_eq_norm] at hc
  change ε ≤ ‖(Y n ω - g (Z n ω)) - 0‖ at hω
  rw [he' ω, sub_zero] at hω
  exact hc.not_ge hω

end Rati.SLT
