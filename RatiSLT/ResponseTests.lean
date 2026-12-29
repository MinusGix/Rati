/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogitEstimator

/-! # Testing exact values of observable coefficients

The computed radius is an error scale up to a finite, unknown
multiplier. Comparing a squared error against this scale yields a
consistent test even for a coefficient that is exactly zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Bool} {H : ProbePlan} {f : ℝ → ℝ}

/-- The reference value b is fixed through time. All choices of b
are covered on the same event, with potentially different times. -/
theorem Follows.estimate_test (hx : Follows P (H.readout f) 1 X) (hf : AnalyticAt ℝ f 0) :
    ∀ᵐ ω ∂P, Tendsto (H.inputs X ω) atTop (𝓝 0) → ∀ k, visible (H.inputs X ω) k →
      ∀ b, ∀ᶠ n in atTop, let a := H.estimate k n (history X n ω)
        (a.value - b) ^ 2 ≤ a.radius ↔ coefficient (signedResponse f) k = b := by
  filter_upwards [hx.response_control] with ω hw hd k hk b
  simp only [estimate_eq]
  refine Triangular.System.fit_test (x := coefficient (signedResponse f)) (fun j _ => ?_)
    (fun j hj => (hk.lower hd hj).scale_limit hd _) b
  obtain ⟨B, hb, he⟩ := remainder_bound hd (signedResponse_analytic hf) j
  exact moment_accurate (hw j) he hb

theorem signedResponse_slope (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0) :
    coefficient (signedResponse f) 1 = iteratedDeriv 1 f 0 := by
  rw [coefficient, iteratedDeriv_one, iteratedDeriv_one,
    (signedResponse_deriv hf).self_of_nhds]
  simp [signedResponse, h₀]

end Rati.SLT.DiscountProbe.ProbePlan
