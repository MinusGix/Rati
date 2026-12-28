/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Calibration

/-!
# Point estimation with an inaccurate probe

The reward estimate from a nominal design d can be used on independent
binary observations with arbitrary true logits 2v. Its mean squared
error is controlled by the sum of squared predictor discrepancies
divided by the regularized information of the nominal design.
-/

noncomputable section
namespace Rati.SLT

open Rati.Learning DiscountProbe BinaryRegression Finset

variable {ι : Type*} [Fintype ι]

theorem BinaryRegression.drift_lipschitz (v u d : ι → ℝ) :
    (drift v d - drift u d) ^ 2 ≤ strength d * strength (v - u) := by
  rw [drift, drift, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (strength_nonneg d))
  simpa only [sq_abs, Pi.sub_apply] using
    pow_le_pow_left₀ (abs_nonneg _) (tanh_lipschitz (u i) (v i)) 2

namespace DiscountProbe

variable [DecidableEq ι] {d : ι → ℝ} {u : ℝ}

theorem estimate_risk_shift (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1) (v : ι → ℝ) :
    (law v).expect (fun a => (estimate d a - u) ^ 2) ≤
      4 / curvature ^ 2 * ((1 + strength (v - fun i => d i * u)) / (1 + strength d)) := by
  let z := fun i => d i * u
  let D := drift v d - drift z d
  have he (a : ι → Bool) :
      (curvature * (1 + strength d)) ^ 2 * (estimate d a - u) ^ 2 ≤
        2 * projection v d a ^ 2 + (4 * D ^ 2 + 4 * u ^ 2) := by
    refine (estimate_score_bound hd hu a).trans ?_
    have hh : score d u a - u = projection v d a + (D - u) := by
      rw [Calibration.score_eq, projection_shift v, Calibration.response]
      change projection v d a + drift v d - (u + drift z d) + u - u = _
      unfold D
      ring
    rw [hh]
    linarith only [sq_nonneg (projection v d a - (D-u)), sq_nonneg (D+u)]
  have ht := (law v).expect_mono he
  rw [ProbDist.expect_const_mul, ProbDist.expect_add, ProbDist.expect_const_mul,
    ProbDist.expect_const] at ht
  have hc := curvature_pos
  have hs := strength_nonneg d
  have hw : D ^ 2 ≤ strength d * strength (v - z) := drift_lipschitz v z d
  have hx : u ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (curvature * (1 + strength d)) ^ 2)).mp
  refine ht.trans (le_trans (b := 4 * (1 + strength d) * (1 + strength (v-z))) ?_ ?_)
  · linarith only [projection_moment_le v d, hs, hw, hx, strength_nonneg (v - z)]
  · unfold z
    exact le_of_eq (by field_simp; simp only [mul_comm])

theorem estimate_risk_relative (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1)
    {v : ι → ℝ} {ε : ℝ} (he : ∀ i, |v i - d i * u| ≤ |d i| * ε) :
    (law v).expect (fun a => (estimate d a - u) ^ 2) ≤
      4 / curvature ^ 2 * (1 / (1 + strength d) + ε ^ 2) := by
  have ht : strength (v - fun i => d i * u) ≤ strength d * ε ^ 2 := by
    rw [strength, strength, sum_mul]
    refine sum_le_sum fun i _ => ?_
    simpa only [mul_pow, sq_abs, Pi.sub_apply] using pow_le_pow_left₀ (abs_nonneg _) (he i) 2
  have hp := strength_nonneg d
  refine (estimate_risk_shift hd hu v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [ht, sq_nonneg ε]

end DiscountProbe
end Rati.SLT
