/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionTails

/-!
# Signal and score under a candidate parameter

The mean shift of the loading score agrees with the loading coordinate
up to a quadratic remainder and the two units of regularization. The
bound is uniform even if the fitted slope is large.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open BinaryRegression

variable {ι : Type*} [Fintype ι] (D : Intervention ι)

def biasCoordinate (w : ℝ × ℝ) := w.1 * (w.2 + D.slope)

def biasEnergy (w : ℝ × ℝ) := D.biasScale * D.biasCoordinate w ^ 2

def biasDrift (w : ℝ × ℝ) := drift (D.logits w.1 w.2) D.loading

theorem energy_split (w : ℝ × ℝ) :
    D.energyAt w = D.rewardScale * w.1 ^ 2 + D.biasEnergy w := by
  unfold energyAt ShiftedQuadratic.quad biasEnergy biasCoordinate
  ring

theorem mean_split (w : ℝ × ℝ) :
    D.meanEnergy w = D.meanBase * w.1 ^ 2 + D.biasEnergy w := by
  unfold meanEnergy ShiftedQuadratic.quad biasEnergy biasCoordinate
  ring

theorem loading_inner (w : ℝ × ℝ) :
    ∑ i, D.loading i * D.logits w.1 w.2 i =
      D.biasScale * D.biasCoordinate w - 2 * w.1 * w.2 := by
  have he (i : ι) : D.loading i * D.logits w.1 w.2 i =
      D.adjustment i * D.loading i * w.1 + D.loading i ^ 2 * (w.1 * w.2) := by
    unfold logits mismatch
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h := congrArg (· * w.1) D.normal_equation
  unfold biasCoordinate biasScale strength
  unfold cross biasScale strength at h
  linarith only [h]

theorem biasDrift_error {w : ℝ × ℝ} (hw : w ∈ square) :
    |D.biasDrift w - D.biasScale * D.biasCoordinate w| ≤ D.energyAt w + 2 := by
  have h := drift_error (D.logits w.1 w.2) (d := D.loading) (fun i => by
    linarith only [D.valid i, abs_nonneg (D.adjustment i)])
  rw [D.loading_inner, ← biasDrift] at h
  have hb : |2 * w.1 * w.2| ≤ 2 := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    obtain ⟨hx, hy⟩ := square_mem.mp hw
    exact mul_le_of_le_one_right (by norm_num)
      ((mul_le_of_le_one_right (abs_nonneg _) hy).trans hx)
  rw [show D.biasDrift w - D.biasScale * D.biasCoordinate w = D.biasDrift w -
      (D.biasScale * D.biasCoordinate w - 2 * w.1 * w.2) - 2 * w.1 * w.2 by ring]
  exact (abs_sub _ _).trans (add_le_add (h.trans (D.energy_ge _)) hb)

theorem directDrift_sq (w : ℝ × ℝ) :
    drift (D.logits w.1 w.2) D.residual ^ 2 ≤ D.rewardScale * D.energyAt w := by
  exact (drift_sq _ _).trans (mul_le_mul (by
    unfold rewardScale
    linarith [sq_nonneg D.slope]) (D.energy_ge _) (strength_nonneg _) D.rewardScale_pos.le)

variable {M : ℝ} {w : ℝ × ℝ}

private theorem local_remainder (hw : w ∈ square) (hM : 1 ≤ M)
    (hk : D.energyAt w ≤ M * D.inflation) :
    (D.biasDrift w - D.biasScale * D.biasCoordinate w) ^ 2 ≤ 68 * M ^ 2 * D.biasScale := by
  have hp := D.energy_nonneg w
  have h := pow_le_pow_left₀ hp hk 2
  rw [mul_pow] at h
  have he := h.trans (mul_le_mul_of_nonneg_left D.inflation_sq (sq_nonneg _))
  have ht : 2 ≤ M ^ 2 * D.biasScale :=
    D.biasScale_ge.trans (le_mul_of_one_le_left D.biasScale_pos.le (one_le_pow₀ hM))
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (D.biasDrift_error hw) 2).trans ?_
  nlinarith only [he, ht, sq_nonneg (D.energyAt w - 2)]

theorem biasDrift_upper (hw : w ∈ square) (hM : 1 ≤ M)
    (hk : D.energyAt w ≤ M * D.inflation) :
    D.biasDrift w ^ 2 / D.biasScale ≤ 2 * D.biasEnergy w + 136 * M ^ 2 := by
  rw [div_le_iff₀ D.biasScale_pos, biasEnergy]
  nlinarith only [D.local_remainder hw hM hk,
    sq_nonneg (D.biasDrift w - 2 * D.biasScale * D.biasCoordinate w)]

theorem biasEnergy_upper (hw : w ∈ square) (hM : 1 ≤ M)
    (hk : D.energyAt w ≤ M * D.inflation) :
    D.biasEnergy w ≤ 2 * (D.biasDrift w ^ 2 / (D.zeroScale + D.biasScale)) + 144 * M ^ 2 := by
  have h : D.biasScale * D.biasEnergy w ≤ 2 * D.biasDrift w ^ 2 +
      136 * M ^ 2 * D.biasScale := by
    rw [biasEnergy]
    nlinarith only [D.local_remainder hw hM hk,
      sq_nonneg (2 * D.biasDrift w - D.biasScale * D.biasCoordinate w)]
  have he : D.biasEnergy w ≤ D.energyAt w := by
    rw [D.energy_split]
    exact le_add_of_nonneg_left (mul_nonneg D.rewardScale_pos.le (sq_nonneg _))
  have hd := D.zeroScale_pos
  have ha := D.biasScale_pos
  have hp := zero_lt_one.trans_le hM
  have hu : D.zeroScale * D.biasEnergy w ≤ M ^ 2 * (8 * (D.zeroScale + D.biasScale)) := by
    have ht := mul_le_mul_of_nonneg_left (he.trans hk) hd.le
    rw [mul_left_comm, mul_comm D.zeroScale D.inflation] at ht
    exact ht.trans (mul_le_mul (by nlinarith) D.inflation_mul
      (mul_nonneg D.inflation_pos.le hd.le) (sq_nonneg _))
  apply (mul_le_mul_iff_left₀ (show 0 < D.zeroScale + D.biasScale by positivity)).mp
  rw [add_mul, mul_assoc 2, div_mul_cancel₀ _ (by positivity)]
  linarith only [h, hu, mul_nonneg (sq_nonneg M) hd.le]

theorem local_score_control (hw : w ∈ square) (hM : 1 ≤ M)
    (hk : D.energyAt w ≤ M * D.inflation) (a : ι → Bool) :
    let B := D.zeroScale + D.biasScale
    let V := projection (D.logits w.1 w.2) D.loading a
    1 + D.meanEnergy w ≤ 160 * M ^ 2 * (1 + D.biasScore a ^ 2 / B) * (1 + V ^ 2 / B) := by
  intro B V
  have hb : 0 < B := add_pos D.zeroScale_pos D.biasScale_pos
  have h₁ : D.meanBase * w.1 ^ 2 ≤ 2 + M := by
    have h := (D.zeroScale_mul (square_mem.mp hw).2).trans hk
    have h₂ : w.1 ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (square_mem.mp hw).1 2
    rw [meanBase, add_mul, div_mul_eq_mul_div]
    exact add_le_add (by linarith only [h₂]) ((div_le_iff₀ D.inflation_pos).mpr h)
  have h₂ : D.biasDrift w ^ 2 / B ≤ 2 * (D.biasScore a ^ 2 / B + V ^ 2 / B) := by
    have he : D.biasDrift w = D.biasScore a - V := by
      unfold biasScore V
      rw [projection_shift (D.logits w.1 w.2)]
      unfold biasDrift
      ring
    rw [he, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (D.biasScore a + V)]) hb.le
  have h₃ : 1 + D.meanEnergy w ≤ 160 * M ^ 2 + 4 * (D.biasScore a ^ 2 / B + V ^ 2 / B) := by
    have hu := D.biasEnergy_upper hw hM hk
    change _ ≤ 2 * (D.biasDrift w ^ 2 / B) + _ at hu
    rw [mean_split]
    nlinarith only [hu, h₁, h₂, hM]
  refine h₃.trans ?_
  have h₄ : 4 ≤ 160 * M ^ 2 := by nlinarith
  have hn : 0 ≤ D.biasScore a ^ 2 / B := by positivity
  have hn' : 0 ≤ V ^ 2 / B := by positivity
  have hm := mul_le_mul_of_nonneg_right h₄ (add_nonneg hn hn')
  linarith only [hm, mul_nonneg (mul_nonneg (by positivity : 0 ≤ 160 * M ^ 2) hn) hn']

end Rati.SLT.DiscountProbe.Intervention
