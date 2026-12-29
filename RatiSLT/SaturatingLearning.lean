/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SaturatingResponse
import RatiSLT.ResponseTests

/-! # Learning reward and mismatch amplitude separately

The ratio of the second derivative to twice the first determines
the amplitude up to a sign change. Test for a vanishing slope
before using that ratio to estimate the reward. No lower bound on
the nonzero amplitude is needed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω} {H : ProbePlan} {s : Stream}
    {p q x y w z : ℝ} {d : ℕ → ℝ}

/-- Candidate reward x and mismatch amplitude y. -/
def plan (H : ProbePlan) (x y : ℝ) := H.readout (curve (x * y) y)

def amplitudeFit (H : ProbePlan) (n : ℕ) (a : Row n) :=
  -H.logitEstimate 2 n a / (2 * H.logitEstimate 1 n a)

def rewardFit (H : ProbePlan) (n : ℕ) (a : Row n) :=
  let b := H.estimate 1 n a
  if b.value ^ 2 ≤ b.radius then 0 else H.logitEstimate 1 n a / amplitudeFit H n a

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem product_limit (hx : Follows P (plan H x y) 1 X) :
    ∀ᵐ ω ∂P, Tendsto (H.inputs X ω) atTop (𝓝 0) → visible (H.inputs X ω) 1 →
      Tendsto (fun n => H.logitEstimate 1 n (history X n ω)) atTop (𝓝 (x * y)) := by
  filter_upwards [hx.logit_limit (curve_analytic _ _)] with ω he hd hv
  simpa only [slope] using he hd 1 hv

theorem zero_test (hx : Follows P (plan H x y) 1 X) :
    ∀ᵐ ω ∂P, Tendsto (H.inputs X ω) atTop (𝓝 0) → visible (H.inputs X ω) 1 →
      ∀ᶠ n in atTop, let b := H.estimate 1 n (history X n ω)
        b.value ^ 2 ≤ b.radius ↔ x * y = 0 := by
  filter_upwards [hx.estimate_test (curve_analytic _ _)] with ω he hd hv
  simpa only [sub_zero, signedResponse_slope (curve_analytic _ _) (curve_zero _ _), slope] using
    he hd 1 hv 0

theorem amplitude_limit (hx : Follows P (plan H x y) 1 X) (hp : x * y ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (H.inputs X ω) atTop (𝓝 0) → visible (H.inputs X ω) 2 →
      Tendsto (fun n => amplitudeFit H n (history X n ω)) atTop (𝓝 y) := by
  filter_upwards [hx.logit_limit (curve_analytic _ _), product_limit hx] with ω he h₁ hd hv
  have ht := he hd 2 hv
  rw [curvature] at ht
  have hu := ht.neg.div ((h₁ hd (hv.lower hd (by decide))).const_mul 2)
    (mul_ne_zero two_ne_zero hp)
  rw [show -(-2 * (x * y) * y) / (2 * (x * y)) = y by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hp)]; ring] at hu
  exact hu

/-- The amplitude can be arbitrarily close to zero but must be
nonzero. The reward itself may be zero. -/
theorem reward_limit (hx : Follows P (plan H x y) 1 X) (hy : y ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (H.inputs X ω) atTop (𝓝 0) → visible (H.inputs X ω) 2 →
      Tendsto (fun n => rewardFit H n (history X n ω)) atTop (𝓝 x) := by
  by_cases hx₀ : x = 0
  · subst x
    filter_upwards [zero_test hx] with ω he hd hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he hd (hv.lower hd (by decide))] with n hn
    exact (ite_eq_left (hn.mpr (zero_mul y))).symm
  have hp := mul_ne_zero hx₀ hy
  filter_upwards [product_limit hx, amplitude_limit hx hp, zero_test hx] with ω he ha hz hd hv
  have hv' : visible (H.inputs X ω) 1 := hv.lower hd (by decide)
  have ht := (he hd hv').div (ha hd hv) hy
  rw [mul_div_cancel_right₀ _ hy] at ht
  refine ht.congr' ?_
  filter_upwards [hz hd hv'] with n hn
  exact (ite_eq_right (mt hn.mp hp)).symm

end Rati.SLT.DiscountProbe.Saturating
