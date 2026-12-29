/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreBarrier
import RatiSLT.ThresholdErrors

/-! # Integrating the weighted likelihood derivative

Multiplication by s(1+sR) cancels the left boundary and
clears the denominator of the rational slope estimate.
The remaining right boundary has strictly positive sign.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology
open LikelihoodOrder

variable {I : Type*} [Fintype I] {r : I → ℝ} {s t z w J R Q F ε : ℝ}
    {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ} {B U : ℝ} {f : A → Bool}

def weightedLikelihood (r : I → ℝ) (R s : ℝ) :=
  s * (1 + s * R) * exp (sampleLog r s)

def weightedSlope (r : I → ℝ) (R s : ℝ) :=
  (1 + 2 * s * R + s * ((1 + s * R) * sampleSlope r s)) * exp (sampleLog r s)

theorem weighted_deriv (hr : ∀ i, -1 < r i) (R : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (weightedLikelihood r R) (weightedSlope r R s) s := by
  have hh := (hasDerivAt_id' s).mul (((hasDerivAt_id' s).mul_const R).const_add 1)
  convert hh.mul (sampleLog_deriv hr hs).exp using 1
  · rfl
  simp only [weightedSlope, Pi.mul_apply]
  ring

theorem sampleLog_continuous (hr : ∀ i, -1 < r i) :
    ContinuousOn (sampleLog r) (Icc (0 : ℝ) 1) :=
  fun _ hs => (sampleLog_deriv hr hs).continuousAt.continuousWithinAt

theorem weighted_integrable (hr : ∀ i, -1 < r i) (R : ℝ) :
    IntervalIntegrable (weightedSlope r R) volume 0 1 := by
  have hs : ContinuousOn (sampleSlope r) (Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      (fun _ he => (cell_factor (hr i) he).ne')
  have hl := sampleLog_continuous hr
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  unfold weightedSlope
  fun_prop

theorem weighted_integral (hr : ∀ i, -1 < r i) (hR : 0 ≤ R) :
    0 < ∫ s in (0 : ℝ)..1, weightedSlope r R s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := weightedLikelihood r R) (fun _ hs => weighted_deriv hr R
      (by rwa [uIcc_of_le zero_le_one] at hs)) (weighted_integrable hr R)]
  simp only [weightedLikelihood, zero_mul, sub_zero]
  positivity

theorem weightedSlope_le (hr : ∀ i, -1 < r i) (hR : ∀ i, r i ≤ R)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    weightedSlope r R s ≤ (1 + (sampleScore r + 2 * R) * s -
      (observedInfo r - R * sampleScore r) * s ^ 2) * exp (sampleLog r s) := by
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left (sampleSlope_bound hr hR hs) hs.1]

end Rati.SLT.Switch
