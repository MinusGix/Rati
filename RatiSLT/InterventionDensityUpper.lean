/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionDrift
import RatiSLT.ShiftedSlices

/-!
# An upper bound on the mean posterior density

The integrated likelihood grows at least exponentially in the absolute
loading score divided by the square root of total information. Under a
candidate parameter, this controls its loading energy up to a centered
noise term. A fourth moment suffices to integrate squared reward.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Rati.Learning BinaryRegression ShiftedQuadratic

private theorem polynomial_exp (S : ℝ) {B : ℝ} (hB : 0 < B) :
    (1 + S ^ 2 / B) ^ 2 ≤ 128 ^ 4 * Real.exp (1 / 2) *
      Real.exp (|S| / (32 * Real.sqrt B) - 1 / 2) := by
  let z := |S| / Real.sqrt B
  have hz : 0 ≤ z := by unfold z; positivity
  have h₁ : 1 + z ≤ 128 * Real.exp (z / 128) := by
    linarith only [Real.add_one_le_exp (z / 128)]
  have h₂ : S ^ 2 / B = z ^ 2 := by
    unfold z
    rw [div_pow, sq_abs, Real.sq_sqrt hB.le]
  rw [h₂]
  calc
    _ ≤ ((1 + z) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith only [hz]) _
    _ ≤ (128 * Real.exp (z / 128)) ^ 4 := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by positivity) h₁ _
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      unfold z
      norm_num
      ring_nf

theorem normalizer_lower :
    ∃ C > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (D : Intervention ι) (a : ι → Bool),
      (1 + D.biasScore a ^ 2 / (D.zeroScale + D.biasScale)) ^ 2 * D.volumeScale ≤
        C * D.normalizer a := by
  refine ⟨128 ^ 4 * Real.exp (1 / 2) * 48, by positivity, fun D a => ?_⟩
  have h := evidence_floor (m := D.slope) (R := D.directScore a) (S := D.biasScore a)
    D.rewardScale_ge D.biasScale_pos.le (D.continuous_relative a)
    (fun w => (D.relative_pos a w).le)
    (fun x y hx hy => (D.relative_bounds a (w := (x, y)) (square_mem.mpr ⟨hx, hy⟩)).1)
  refine (mul_le_mul_of_nonneg_right
    (polynomial_exp _ (add_pos D.zeroScale_pos D.biasScale_pos)) D.volumeScale_pos.le).trans ?_
  rw [mul_assoc, mul_assoc (_ * _) 48]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {ι : Type*} [Fintype ι] (D : Intervention ι)

theorem meanEnergy_nonneg (w : ℝ × ℝ) : 0 ≤ D.meanEnergy w := by
  rw [D.mean_split, biasEnergy]
  have := D.biasScale_pos
  have := D.meanBase_ge
  positivity

theorem density_upper {M : ℝ} (hM : 1 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (D : Intervention ι) (w : ℝ × ℝ), w ∈ square → D.energyAt w ≤ M * D.inflation →
      (1 + D.meanEnergy w) ^ 2 * D.density w ≤ C / D.volumeScale := by
  obtain ⟨C, hC, hc⟩ := normalizer_lower
  have hM' := zero_lt_one.trans_le hM
  refine ⟨(160 * M ^ 2) ^ 2 * C * (64 * Real.sqrt 2), by positivity, fun D w hw hk => ?_⟩
  let v := D.logits w.1 w.2
  let B := D.zeroScale + D.biasScale
  have hb : 0 < B := add_pos D.zeroScale_pos D.biasScale_pos
  have hd : strength D.loading ≤ B := by
    unfold B biasScale
    linarith only [D.zeroScale_pos]
  have h (a : _ → Bool) :
      (D.volumeScale * (1 + D.meanEnergy w) ^ 2) * (D.normalizer a)⁻¹ ≤
        ((160 * M ^ 2) ^ 2 * C) * (1 + projection v D.loading a ^ 2 / B) ^ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (D.normalizer_pos a)]
    have hp := D.meanEnergy_nonneg w
    have h := pow_le_pow_left₀ (by positivity) (D.local_score_control hw hM hk a) 2
    rw [mul_pow, mul_pow] at h
    refine (mul_le_mul_of_nonneg_left h D.volumeScale_pos.le).trans ?_
    have he := mul_le_mul_of_nonneg_left (hc D a)
      (show 0 ≤ (160 * M ^ 2) ^ 2 * (1 + projection v D.loading a ^ 2 / B) ^ 2 by positivity)
    unfold v B at *
    linarith only [he]
  have he := (D.experiment w).expect_mono h
  rw [ProbDist.expect_const_mul, ProbDist.expect_const_mul] at he
  rw [le_div_iff₀ D.volumeScale_pos, mul_comm _ D.volumeScale, ← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (projection_fourth v D.loading hb hd)
    (by positivity))

end Rati.SLT.DiscountProbe.Intervention
