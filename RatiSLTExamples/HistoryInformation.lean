/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.NestedLaplace
import RatiSLTExamples.HistoryGeometry
import RatiSLTExamples.SpeedExponents

/-!
# Comparing power-law histories with nested Laplace integrals

Uniform comparisons in the parameter and the hidden exponent. The
upper and lower kernels have different positive constants. They lead
to the same sublevel exponents in each of the two parameters.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Finset BinaryEvidence BinaryRegression Filter UnknownSpeed

variable {U : Type*} {f : U → ℝ} {z : U × ℝ} {b : ℝ} {n : ℕ}

def curve (f : U → ℝ) := sequence (fun w : U × ℝ => f w.1) Prod.snd

theorem energy_upper (hn : 1 ≤ n) (hz : z.2 ≤ b) :
    energy (curve f) n z ≤ nestedLoss (fun w => 1/2 * f w ^ 2)
      (fun α => 2 * speedGap b α) (endpointStrength b n) (Real.log n) z := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : Real.exp (Real.log n * (2 * speedGap b z.2)) =
      ((n : ℝ) ^ (b - z.2)) ^ 2 := by
    rw [speedGap, max_eq_left (sub_nonneg.mpr hz), ← Real.rpow_def_of_pos hp,
      mul_comm (2 : ℝ), ← Nat.cast_ofNat (n := 2), Real.rpow_mul_natCast hp.le]
  rw [energy, nestedLoss, he, ← Fin.sum_univ_eq_sum_range]
  unfold endpointStrength strength
  rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hu := Real.rpow_le_rpow (by positivity : 0 ≤ (↑(i.val + 1) : ℝ))
    (show (↑(i.val + 1) : ℝ) ≤ n by exact_mod_cast i.isLt) (sub_nonneg.mpr hz)
  simp only [curve, sequence, cumulative]
  rw [decay_factor z.2 b, mul_pow, mul_pow]
  have h := pow_le_pow_left₀ (by positivity) hu 2
  linarith only [mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ decay b (i.val + 1) ^ 2 * f z.1 ^ 2)]

theorem separation_lower (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hb : b ≤ 1 / 2)
    (hz : z.2 ∈ Set.Icc 0 b) (hf : |f z.1| ≤ 1) :
    nestedLoss (fun w => curvature ^ 2 / 72 * f w ^ 2) (speedGap b)
      (endpointStrength b n) (Real.log n) z ≤
      separation (curve f) (cumulative (decay b) n) (endpointStrength b n) z := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : Real.exp (Real.log n * speedGap b z.2) =
      ((n : ℝ) ^ ((b - z.2) / 2)) ^ 2 := by
    rw [speedGap, max_eq_left (sub_nonneg.mpr hz.2), ← Real.rpow_def_of_pos hp,
      ← Real.rpow_mul_natCast hp.le, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hB : 0 < endpointStrength b n := (show 0 < (n : ℝ) ^ (1/2-b) * (logSize n/4) by
    have : 0 < logSize n := by linarith
    positivity).trans_le (strength_lower hn hl hb)
  have hc := curvature_pos
  have hs := pow_le_pow_left₀ (by positivity) (drift_lower_abs hn hl hb hz.1 hz.2 hf) 2
  rw [sq_abs] at hs
  rw [nestedLoss, he, separation, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hs
  simp only [mul_pow, sq_abs]
  ring

end Rati.SLT.DiscountProbe.Ages
