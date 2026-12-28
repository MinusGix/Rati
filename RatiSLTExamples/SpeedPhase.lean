/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SpeedMinimax
import RatiSLTExamples.SignalScales

/-!
# The threshold for learning a speed at vanishing signals

The logarithm of the signal floor, divided by log n, acts as an extra
power of decay. Up to an additive O(log log n / log n), the speed
resolution is the excess over one half, clipped to the band width.
This estimate is uniform, even when all three design parameters vary.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter Set
open scoped Topology

def speedAmbiguity (δ a b : ℝ) (n : ℕ) :=
  min (b - a) (max 0 (b - 1 / 2 - Real.log δ / Real.log n))

def phaseError (n : ℕ) := 2 * Real.log (Real.log n) / Real.log n

theorem phaseError_zero : Tendsto phaseError atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  unfold phaseError
  simpa only [Function.comp_def, one_mul, add_zero, pow_one, mul_zero,
    mul_div_assoc] using ht.const_mul 2

variable {n : ℕ} {δ a b : ℝ}

private theorem log_one_add (x : ℝ) (hx : 0 < x) :
    Real.log (1 + x) ≤ Real.log 2 + max 0 (Real.log x) := by
  rcases le_total x 1 with hu | hu
  · exact (Real.log_le_log (by positivity) (by linarith : 1 + x ≤ 2)).trans
      (le_add_of_nonneg_right (le_max_left _ _))
  have he := Real.log_le_log (by positivity) (by linarith : 1 + x ≤ 2 * x)
  rw [Real.log_mul (by norm_num) hx.ne'] at he
  exact he.trans (add_le_add_right (le_max_right _ _) _)

namespace Valid

variable (h : Valid b n)
include h

theorem log_noise (hδ : 0 < δ) :
    |Real.log (speedNoise δ b n) - ((b - 1 / 2) * Real.log n - Real.log δ)| ≤
      Real.log (Real.log n) := by
  have hl := h.large
  have hp := h.hp
  have hw := h.wp
  have hu : load b n ≤ Real.log n := by
    unfold load
    linarith only [hl, mul_nonneg h.nonneg h.lp.le]
  have hv : width b n ≤ Real.log n := by linarith [h.width_short]
  have hi := h.ip
  have h₁ := Real.log_le_log hp hu
  have h₂ := Real.log_le_log hw hv
  have h₃ := Real.log_nonneg (show 1 ≤ load b n by linarith [h.four])
  have h₄ := Real.log_nonneg (show 1 ≤ width b n by linarith [h.two])
  rw [speedNoise, Real.log_div hp.ne' (by positivity), Real.log_mul hδ.ne' (by positivity),
    Real.log_sqrt hi.le, info, Real.log_mul (Real.rpow_pos_of_pos h.np _).ne' hw.ne',
    Real.log_rpow h.np, abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

theorem phase_error (hδ : 0 < δ) :
    |resolution δ a b n - speedAmbiguity δ a b n| ≤ phaseError n := by
  have hl := h.lp
  have hm := Real.log_nonneg (show 1 ≤ Real.log n by linarith [h.large])
  have he : 0 ≤ phaseError n := by unfold phaseError; positivity
  have hq := h.speedNoise_pos hδ
  have hx := abs_le.mp (h.log_noise hδ)
  have hu := log_one_add _ hq
  have ht := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (by linarith [h.large] : 2 ≤ Real.log n)
  have hv := Real.log_nonneg (le_add_of_nonneg_right hq.le : 1 ≤ 1 + speedNoise δ b n)
  have hy := Real.log_le_log hq (le_add_of_nonneg_left zero_le_one)
  unfold resolution speedAmbiguity
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by rwa [sub_self, abs_zero]) ?_)
  rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
  constructor
  · refine max_le (add_nonneg (div_nonneg hv hl.le) he) ?_
    unfold phaseError
    field_simp
    linarith only [hx.1, hy, hm]
  · have hg : max 0 (Real.log (speedNoise δ b n)) ≤ Real.log (Real.log n) +
        Real.log n * max 0 (b - 1 / 2 - Real.log δ / Real.log n) := by
      refine max_le (add_nonneg hm (mul_nonneg hl.le (le_max_left _ _))) ?_
      refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hl.le) _)
      field_simp
      linarith only [hx.2]
    unfold phaseError
    field_simp at hg ⊢
    linarith only [hu, hg, ht]

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
