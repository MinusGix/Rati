/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandSpread
import RatiSLTExamples.BandEstimator

/-!
# A change of speed that hides a change of reward

Compare (1,b) with (n^(-d), b-d). They have identical predictors
at age n. At other ages the discrepancy is controlled by d times the
log distance to n. This gives a matching lower bound even if the speed
interval depends on the horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryRegression Set Finset

variable {n : ℕ} {a b d : ℝ}

def shift (b d : ℝ) (n : ℕ) := (Real.exp (-(Real.log n * d)), b - d)

def step (a b : ℝ) (n : ℕ) :=
  min (b - a) (1 / (32 * width b n * Real.sqrt (info b n)))

theorem shifted_predictor (b d : ℝ) (i : Fin n) :
    predictor n (shift b d n) i =
      cumulative (decay b) n i * Real.exp (-(lag n i * d)) := by
  rw [predictor_at b]
  simp only [shift, sub_sub_cancel, Real.rpow_def_of_pos (by positivity : 0 < (↑(i.val+1) : ℝ)),
    ← Real.exp_add, lag]
  congr 2
  ring

theorem predictor_distance (b : ℝ) (n : ℕ) (hd : 0 ≤ d) :
    strength (predictor n (shift b d n) - predictor n (1,b)) ≤ spread b n * d ^ 2 := by
  rw [strength, spread, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply, shifted_predictor, show predictor n (1,b) i =
    cumulative (decay b) n i * 1 from rfl, ← mul_sub, mul_pow, mul_assoc,
    ← mul_pow (lag n i) d]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (cumulative (decay b) n i))
  have hp := mul_nonneg (lag_mem i).1 hd
  have ht := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  rw [← neg_sq, neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ht)
    (by linarith only [Real.add_one_le_exp (-(lag n i * d))]) 2

theorem exp_loss {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : t / 2 ≤ 1 - Real.exp (-t) := by
  rw [Real.exp_neg]
  have he : (Real.exp t)⁻¹ ≤ (t + 1)⁻¹ :=
    inv_anti₀ (by positivity) (Real.add_one_le_exp t)
  have hv : (t+1)⁻¹ ≤ 1 - t / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  linarith only [he, hv]

namespace Valid

variable (h : Valid b n)
include h

theorem step_mem (hab : a ≤ b) : step a b n ∈ Icc 0 (b-a) := by
  have hw := h.wp
  exact ⟨le_min (sub_nonneg.mpr hab) (by positivity), min_le_left _ _⟩

theorem shift_mem (hab : a ≤ b) : shift b (step a b n) n ∈ band a b := by
  have ht := h.step_mem hab
  exact ⟨⟨le_trans (by norm_num) (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h.lp.le ht.1))⟩,
    by dsimp [shift]; linarith only [ht.2], sub_le_self _ ht.1⟩

theorem step_small : Real.log n * step a b n ≤ 1 := by
  have hw := h.wp
  have hi := h.ip
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) h.lp.le).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [h.product, mul_le_mul_of_nonneg_left h.load_small hw.le, h.lp]

theorem step_large :
    min (uncertainty a b n ^ 2) (load b n ^ 2 / info b n) / 1024 ≤
    (Real.log n * step a b n) ^ 2 := by
  rcases le_total (b-a) (1 / (32 * width b n * Real.sqrt (info b n))) with ht | ht
  · rw [step, min_eq_left ht, mul_comm, ← uncertainty]
    linarith only [min_le_left (uncertainty a b n ^ 2) (load b n ^ 2 / info b n),
      sq_nonneg (uncertainty a b n)]
  · have hw := h.wp
    have hi := h.ip
    rw [step, min_eq_right ht]
    refine (div_le_div_of_nonneg_right (min_le_right _ _)
      (by norm_num : (0 : ℝ) ≤ 1024)).trans_eq ?_
    rw [← h.product, mul_pow, div_pow, mul_pow (32 * _), Real.sq_sqrt hi.le]
    field_simp
    ring

theorem shift_gap (hab : a ≤ b) :
    min (uncertainty a b n ^ 2) (load b n ^ 2 / info b n) / 4096 ≤
      (1 - (shift b (step a b n) n).1) ^ 2 := by
  have hp := mul_nonneg h.lp.le (h.step_mem hab).1
  have ht := pow_le_pow_left₀ (by positivity) (exp_loss hp h.step_small) 2
  simp only [shift]
  linarith only [h.step_large (a := a), ht]

theorem shift_distance (hab : a ≤ b) :
    strength (predictor n (shift b (step a b n) n) - predictor n (1,b)) ≤ 1 := by
  have hw := h.wp
  have hi := h.ip
  have hd := (h.step_mem hab).1
  refine (predictor_distance _ _ hd).trans ((mul_le_mul h.spread_bound
    (pow_le_pow_left₀ hd (min_le_right _ _) 2) (sq_nonneg _) (by positivity)).trans ?_)
  rw [div_pow, mul_pow (32 * _), Real.sq_sqrt hi.le]
  field_simp
  norm_num

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
