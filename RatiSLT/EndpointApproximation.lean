/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ClippedEndpoint

/-! # Bayes regret from the posterior at the endpoint

As prices diverge, all finite experiments obey the same
asymptotic identity under one fixed prior. There is no restriction
on how their data laws change with the price.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] [MeasurableSingletonClass W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] (P : ∀ n, LawFamily W (Y n))
    (π : Measure W) [IsProbabilityMeasure π] {C : ℕ → ℝ}

theorem endpoint_approximation (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => (P n).optimalRisk π (D.regret (C n)) -
      π.real {D.endpoint} * D.endpointRisk (P n) π (C n)) atTop (𝓝 0) := by
  obtain ⟨M, _, hu⟩ := (BoundedReport.of_continuous D.safe_continuous).bound
  have he (w) := (le_abs_self (D.safe w)).trans (hu w)
  have hM := D.safe_pos.trans_le (he D.endpoint)
  have ht : Tendsto (fun n => Real.sqrt (C n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hc
  have h₁ := ((D.safe_integral π hc).sub_const (π.real {D.endpoint} * D.safe D.endpoint)).abs
  have h₂ := ((D.ceiling hM).safe_integral π ht).sub_const (π.real {D.endpoint} * M)
  have h₃ := (tendsto_const_nhds (x := M)).div_atTop ht
  have hl := h₁.add (h₂.add h₃)
  change Tendsto _ atTop (𝓝 (|π.real {D.endpoint} * D.safe D.endpoint -
    π.real {D.endpoint} * D.safe D.endpoint| +
      (π.real {D.endpoint} * M - π.real {D.endpoint} * M + 0))) at hl
  simp only [sub_self, abs_zero, add_zero] at hl
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun n => abs_nonneg _) ?_ hl
  filter_upwards [hc.eventually (eventually_ge_atTop 0), ht.eventually (eventually_gt_atTop 0)]
    with n hn hs
  have hh := D.endpoint_error (P n) (π := π) hM he hn hs
  rw [Real.div_sqrt] at hh
  exact hh

theorem limit_iff (hc : Tendsto C atTop atTop) (b : ℝ) :
    Tendsto (fun n => (P n).optimalRisk π (D.regret (C n))) atTop (𝓝 b) ↔
      Tendsto (fun n => π.real {D.endpoint} * D.endpointRisk (P n) π (C n)) atTop (𝓝 b) := by
  have ht := D.endpoint_approximation P π hc
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub ht
  intro h
  simpa only [sub_add_cancel, zero_add] using ht.add h

theorem scaled_limit_iff (hc : Tendsto C atTop atTop) (hp : 0 < π.real {D.endpoint}) (a : ℝ) :
    Tendsto (fun n => (P n).optimalRisk π (D.regret (C n))) atTop
      (𝓝 (π.real {D.endpoint} * a)) ↔
    Tendsto (fun n => D.endpointRisk (P n) π (C n)) atTop (𝓝 a) := by
  rw [D.limit_iff P π hc]
  refine ⟨fun h => ?_, fun h => h.const_mul _⟩
  simpa only [mul_div_cancel_left₀ _ hp.ne'] using h.div_const (π.real {D.endpoint})

end PricedChoice

end Rati.SLT.LawFamily
