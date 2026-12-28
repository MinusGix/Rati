/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeSpike
import RatiSLT.ProbeInformation
import RatiSLT.SpikeRegular

/-! # Local powers of the probe likelihood

At zero signal the leading discrepancy is v²/2 per unit of information.
The local remainder bound holds uniformly for finite designs with
multipliers in the unit interval.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {ι Ω W : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {d : ι → ℝ} {X : ι → Ω → Bool}
  {f : W → ℝ} {S : Set W} {s v δ : ℝ}

omit [DecidableEq ι] in
theorem divergence_zero_error (hd : ∀ i, |d i| ≤ 1) (v : ℝ) :
    |strength d * v ^ 2 / 2 - divergence d 0 v| ≤ v ^ 2 * (strength d * v ^ 2 / 2) := by
  have hd' (i : ι) : |d i * v| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hd i)
  have he := divergence_quadratic_error hd' (u := 0) (v := 1) (by simp) (by simp)
  have hB : strength (fun i => d i * v) = strength d * v ^ 2 := by
    simp only [strength, mul_pow, Finset.sum_mul]
  rw [hB] at he
  simpa only [divergence, sub_zero, one_pow, mul_one, mul_zero, sq_abs, ← mul_div_assoc] using he

theorem ratio_power (d : ι → ℝ) (s v : ℝ) :
    (probeChannel d 0).expect (fun x => (likelihood d x v / likelihood d x 0) ^ s) =
      Real.exp (divergence d 0 (s * v) - s * divergence d 0 v) := by
  have he (x : ι → Bool) : (likelihood d x v / likelihood d x 0) ^ s =
      Real.exp (-(s * divergence d 0 v)) * Real.exp (s * v * score d 0 x) := by
    rw [likelihood_ratio, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [ProbDist.expect_const_mul, score_mgf, zero_add, ← Real.exp_add, sub_eq_neg_add]

theorem ratio_power_bound (hd : ∀ i, |d i| ≤ 1) (hs : 0 < s) (hδ : 0 < δ)
    (ht : 1 / δ ≤ 2 + strength d) (hv : v ^ 2 / 2 ≤ δ / (4 * s)) :
    (probeChannel d 0).expect (fun x => (likelihood d x v / likelihood d x 0) ^ s) ≤
      Real.exp ((s * (s - 1) + δ) * ((2 + strength d) * (v ^ 2 / 2))) := by
  rw [ratio_power, Real.exp_le_exp]
  have hu := divergence_upper d 0 (s * v)
  rw [sub_zero] at hu
  have hl := (abs_le.mp (divergence_zero_error hd v)).2
  have hB := strength_nonneg d
  have hs' : s * v ^ 2 ≤ δ / 2 := by linarith only [(le_div_iff₀ (by positivity)).mp hv]
  have hm : 0 ≤ 2 * (s * (s - 1)) + δ * (2 + strength d) / 2 := by
    nlinarith only [(div_le_iff₀ hδ).mp ht, sq_nonneg (2 * s - 1)]
  linarith only [hu, mul_le_mul_of_nonneg_left hl hs.le,
    mul_le_mul_of_nonneg_right hs' (show 0 ≤ strength d * (v ^ 2 / 2) by positivity),
    mul_nonneg hm (sq_nonneg v), mul_nonneg hδ.le (sq_nonneg v)]

end Rati.SLT.DiscountProbe
