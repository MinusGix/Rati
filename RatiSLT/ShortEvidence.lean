/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdjustedMoment
import RatiSLT.ProbeExpectation

/-! # The part of product evidence due to small multipliers

Under the null, the expectation of this part of the evidence ratio
is exactly the prior width w. This controls small multipliers even
when a deterministic bound on the likelihood would be too large.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set ScaleIdentity

variable {F G : ℝ → ℝ} {p w ρ r : ℝ}

def shortEvidence (F : ℝ → ℝ) (w : ℝ) := (∫ t in (0 : ℝ)..w, slice F t) / 2

theorem shortEvidence_nonneg (hf : ∀ x, 0 ≤ F x) (hw : 0 ≤ w) : 0 ≤ shortEvidence F w :=
  div_nonneg (intervalIntegral.integral_nonneg hw fun _ _ =>
    integral_nonneg fun _ => hf _) zero_le_two

theorem shortEvidence_sum {α : Type*} [Fintype α] (F : α → ℝ → ℝ) (w : ℝ)
    (hc : ∀ a, Continuous (F a)) (he : ∀ x, ∑ a, F a x = 1) :
    ∑ a, shortEvidence (F a) w = w := by
  have hs (t : ℝ) : ∑ a, slice (F a) t = 2 := by
    simp only [slice]
    rw [← integral_finsetSum _ (f := fun a x => F a (t * x))
      (fun a _ => (show Continuous (fun x => F a (t * x)) by fun_prop).integrableOn_Icc)]
    simp_rw [he]
    norm_num [Real.volume_Icc]
  simp only [shortEvidence, ← Finset.sum_div]
  rw [← intervalIntegral.integral_finsetSum
    (f := fun a => slice (F a)) (fun a _ => (continuous_slice (hc a)).intervalIntegrable _ _)]
  simp_rw [hs]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel_right₀ _ two_ne_zero]

def signalTilt (p : ℝ) (F : ℝ → ℝ) (x : ℝ) := |x| ^ p * F x

theorem continuous_signalTilt (hp : 0 ≤ p) (hc : Continuous F) : Continuous (signalTilt p F) :=
  ((Real.continuous_rpow_const hp).comp continuous_abs).mul hc

theorem signalTilt_nonneg (hf : ∀ x, 0 ≤ F x) (p x : ℝ) : 0 ≤ signalTilt p F x :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (hf x)

theorem shortEvidence_tilt (hc : Continuous F) (hf : ∀ x, 0 ≤ F x)
    (hp : 0 ≤ p) (hw : 0 ≤ w) :
    shortEvidence (signalTilt p F) w ≤ w ^ p * shortEvidence F w := by
  rw [shortEvidence, shortEvidence, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hw
    ((continuous_slice (continuous_signalTilt hp hc)).intervalIntegrable _ _)
    (((continuous_slice hc).intervalIntegrable _ _).const_mul _) ?_) zero_le_two
  intro t ht
  rw [slice, slice, ← integral_const_mul]
  have hi : Continuous (fun x => signalTilt p F (t * x)) :=
    (continuous_signalTilt hp hc).comp (by fun_prop : Continuous (fun x => t * x))
  have hj : Continuous (fun x => F (t * x)) := by fun_prop
  refine setIntegral_mono_on hi.integrableOn_Icc (hj.integrableOn_Icc.const_mul _)
    measurableSet_Icc fun x hx => ?_
  have hx' : |t * x| ≤ w := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right ht.1 (abs_le.mpr hx)).trans ht.2
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx' hp) (hf _)

end Rati.SLT.ProductModel

namespace Rati.SLT.DiscountProbe
open Rati.Learning ProductModel MeasureTheory

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  {d : ι → ℝ} {Y : ι → Ω → Bool}

theorem IsProbeSample.short_mean (hx : IsProbeSample P d 0 Y) (w : ℝ) :
    (∫ ω, shortEvidence (likelihood d (fun i => Y i ω)) w /
      likelihood d (fun i => Y i ω) 0 ∂P) = w := by
  classical
  rw [hx.integral_joint (fun a => shortEvidence (likelihood d a) w / likelihood d a 0)]
  unfold ProbDist.expect
  simp_rw [probeChannel_apply, mul_div_cancel₀ _ (likelihood_pos _ _ _).ne']
  exact shortEvidence_sum (likelihood d) w (continuous_likelihood d) fun x =>
    (probeChannel d x).sum_eq_one

end Rati.SLT.DiscountProbe
