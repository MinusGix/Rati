/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryGeometry

/-!
# Information in a band of possible speeds

Allow the endpoint b of the speed interval to vary with n, up to and
including 1 / 2. Write z = (1 - 2b) log n. The effective length on
the log-age axis is T = log n / (4 + z / 4). Total information at b
is comparable to exp(z) T with absolute constants. The choice of 4
ensures there is room for three intervals of length T.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Finset Set

def load (b : ℝ) (n : ℕ) := 4 + (1 - 2 * b) * Real.log n / 4

def width (b : ℝ) (n : ℕ) := Real.log n / load b n

def info (b : ℝ) (n : ℕ) := (n : ℝ) ^ (1 - 2 * b) * width b n

structure Valid (b : ℝ) (n : ℕ) : Prop where
  nonneg : 0 ≤ b
  subcritical : b ≤ 1 / 2
  large : 16 ≤ Real.log n

variable {b : ℝ} {n : ℕ} (h : Valid b n)

namespace Valid

include h

theorem one : 1 ≤ n := by
  by_contra! hn
  have := h.large
  norm_num [show n = 0 by omega] at this

theorem np : 0 < (n : ℝ) := by exact_mod_cast h.one

theorem lp : 0 < Real.log n := by linarith [h.large]

theorem gap : 0 ≤ 1 - 2 * b := by linarith [h.subcritical]

theorem four : 4 ≤ load b n :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg h.gap h.lp.le) (by norm_num))

theorem hp : 0 < load b n := by linarith [h.four]

theorem product : width b n * load b n = Real.log n := div_mul_cancel₀ _ h.hp.ne'

theorem two : 2 ≤ width b n := by
  rw [width, le_div_iff₀ h.hp, load]
  linarith only [h.large, mul_nonneg h.nonneg h.lp.le]

theorem wp : 0 < width b n := by linarith [h.two]

theorem ip : 0 < info b n := mul_pos (Real.rpow_pos_of_pos h.np _) h.wp

theorem load_small : load b n ≤ 5 * Real.sqrt (info b n) := by
  have h₁ : Real.exp (Real.log n * (1 - 2 * b) / 2) ≤ Real.sqrt (info b n) := by
    rw [Real.le_sqrt (Real.exp_pos _).le h.ip.le, sq, ← Real.exp_add,
      add_halves, ← Real.rpow_def_of_pos h.np]
    exact le_mul_of_one_le_right (by positivity) (by linarith [h.two])
  unfold load
  linarith only [h₁, Real.add_one_le_exp (Real.log n * (1 - 2 * b) / 2),
    mul_nonneg h.gap h.lp.le]

theorem gap_width : (1 - 2 * b) * width b n ≤ 4 := by
  rw [width, ← mul_div_assoc, div_le_iff₀ h.hp, load]
  linarith

theorem width_short : 4 * width b n ≤ Real.log n := by
  rw [mul_comm]; simpa only [h.product] using mul_le_mul_of_nonneg_left h.four h.wp.le

theorem gap_or_width :
    Real.log n ≤ 6 * width b n ∨ 1 ≤ (1 - 2 * b) * width b n := by
  rcases le_total (load b n) 6 with hh | hh
  · exact Or.inl (by linarith only [h.product, mul_le_mul_of_nonneg_left hh h.wp.le])
  right
  rw [width, ← mul_div_assoc, le_div_iff₀ h.hp]
  unfold load at *
  linarith only [hh]

theorem info_upper : endpointStrength b n ≤ 10 * info b n := by
  have hp := h.np
  have hx := h.wp
  rcases h.gap_or_width with hs | hs
  · have ht : endpointStrength b n ≤ (n : ℝ) ^ (1 - 2 * b) * harmonic n := by
      rw [endpointStrength, ← strength_critical_cumulative, strength, strength, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [cumulative, cumulative, decay_factor b (1 / 2), mul_pow,
        ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
        show (1/2 - b) * 2 = 1 - 2*b by ring]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast i.isLt) h.gap) (sq_nonneg _)
    exact ht.trans (show _ ≤ 10 * ((n : ℝ) ^ (1 - 2 * b) * width b n) from by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [h.two, harmonic_le_one_add_log n])
        (by positivity))
  have hu : 0 < 1 - 2 * b := pos_of_mul_pos_left (zero_lt_one.trans_le hs) hx.le
  have ht := cumulative_le_power h.nonneg (by linarith : b < 1 / 2) h.one
  refine ht.trans ?_
  rw [div_le_iff₀ hu, info]
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1-2*b)),
    (by positivity : 0 < (n : ℝ) ^ (1-2*b))]

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
