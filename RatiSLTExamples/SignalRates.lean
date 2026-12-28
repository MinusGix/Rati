/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalTail
import RatiSLT.ReportComparison

/-!
# Almost sure posterior rates off the zero signal

For a fixed nonzero signal x and a true speed b through 1 / 2, a
polynomially thick prior learns both. The signal error pays an
extrapolation factor h². Speed error gains a factor T². The latter
is clipped because the prior may allow arbitrarily large speeds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set BinaryEvidence
open scoped Topology

def signalLoss {W : Type*} (f : W → ℝ) (x : ℝ) (w : W) := (f w - x) ^ 2

def speedLoss {W : Type*} (α : W → ℝ) (b : ℝ) (w : W) := min 1 ((α w - b) ^ 2)

variable {x b K : ℝ} {n m : ℕ} {W : Type*} {f α : W → ℝ}

theorem signalLoss_le {w : W} (hx : |x| ≤ 1) (hw : |f w| ≤ 1) :
    |signalLoss f x w| ≤ 4 := by
  rw [signalLoss, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have ht := (abs_sub (f w) x).trans (add_le_add hw hx)
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (by norm_num)

theorem speedLoss_le (α : W → ℝ) (b : ℝ) (w : W) : |speedLoss α b w| ≤ 4 := by
  rw [speedLoss, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact (min_le_left _ _).trans (by norm_num)

namespace Valid

variable (h : Valid b n)
include h

theorem width_le_info : width b n ≤ info b n := by
  linarith only [h.width_short, h.log_le_info]

theorem loss_nonneg : 0 ≤ lossScale b n :=
  div_nonneg (Real.log_nonneg (by linarith only [h.two, h.width_le_info])) h.ip.le

theorem tail_small (hl : 1 ≤ Real.log (info b n)) :
    tailRate b n ≤ speedScale b n ∧ speedScale b n ≤ rewardScale b n := by
  have hp := h.ip
  have hw := h.wp
  constructor
  · unfold tailRate speedScale lossScale
    rw [← one_div]
    field_simp
    have he := pow_le_pow_left₀ hw.le h.width_le_info 2
    nlinarith only [he, mul_le_mul_of_nonneg_right (show 1 ≤ info b n by
      linarith only [h.two, h.width_le_info]) (sq_nonneg (info b n)),
      mul_le_mul_of_nonneg_right hl (pow_nonneg hp.le 3)]
  · exact (div_le_self h.loss_nonneg (one_le_pow₀ (by linarith only [h.two]))).trans
      (le_mul_of_one_le_left h.loss_nonneg (one_le_pow₀ (by linarith only [h.four])))

theorem block_rates (hm : m ∈ Icc n (2 * n)) :
    rewardScale b n ≤ 16 * rewardScale b m ∧ speedScale b n ≤ 16 * speedScale b m := by
  have hl := h.loss_compare hm
  have hp := (h.next hm.1).loss_nonneg
  constructor
  · have hu := pow_le_pow_left₀ (by linarith only [h.four] : 0 ≤ 1 + load b n)
      (add_le_add_right (h.load_mono hm.1) 1) 2
    unfold rewardScale
    exact (mul_le_mul hu hl h.loss_nonneg (sq_nonneg _)).trans (by
      linarith only [mul_nonneg (sq_nonneg (1 + load b m)) hp])
  · unfold speedScale
    rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos h.wp) (sq_pos_of_pos (h.next hm.1).wp)]
    exact (mul_le_mul hl (pow_le_pow_left₀ (h.next hm.1).wp.le (h.width_double hm) 2)
        (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem inside_rates (hx : |x| ≤ 1) (hx' : x ≠ 0) (hK : K * lossScale b n ≤ 1)
    {w : W} (hw : |f w| ≤ 1) (he : w ∉ outside f α x b K n) :
    |signalLoss f x w| ≤ K * rewardScale b n ∧
    |speedLoss α b w| ≤ K * speedScale b n := by
  have hs : error x b n (f w, α w) ^ 2 < K * lossScale b n := lt_of_not_ge he
  obtain ⟨ht, hu⟩ := parameter_bounds (w := (f w, α w)) h hx hx' hw
    (by nlinarith only [hs.trans_le hK])
  constructor
  · rw [signalLoss, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hs.le (sq_nonneg _)).trans_eq (by unfold rewardScale; ring)
  · have hu' := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) h.wp.le) ht 2
    rw [mul_pow, sq_abs, sub_sq_comm] at hu'
    rw [speedLoss, abs_of_nonneg (le_min zero_le_one (sq_nonneg _)), speedScale,
      ← mul_div_assoc]
    exact (min_le_right _ _).trans ((le_div_iff₀ (sq_pos_of_pos h.wp)).mpr (hu'.trans hs.le))

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
