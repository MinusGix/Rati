/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandScale

/-!
# Spread of log ages

The squared log distance to the last observation, weighted by the
available information, costs at most a constant times width squared.
This makes it possible for two different exponents to give close
experiments even if their rewards differ appreciably.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Finset

variable {n : ℕ} {b : ℝ}

def lag (n : ℕ) (i : Fin n) := Real.log n - Real.log (↑(i.val + 1) : ℝ)

def spread (b : ℝ) (n : ℕ) :=
  ∑ i : Fin n, cumulative (decay b) n i ^ 2 * lag n i ^ 2

theorem lag_mem (i : Fin n) : lag n i ∈ Set.Icc 0 (Real.log n) :=
  ⟨sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast i.isLt)),
   sub_le_self _ (Real.log_nonneg (by norm_cast; omega))⟩

private theorem lag_square {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    s ^ 2 ≤ (4 / t) ^ 2 * Real.exp (s * (t/2)) := by
  have hu : s ≤ 4 / t * Real.exp (s * t / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    linarith only [Real.add_one_le_exp (s * t / 4)]
  have he := pow_le_pow_left₀ hs hu 2
  rwa [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show s*t/4 + s*t/4 = s * (t/2) by ring] at he

private theorem lag_bound (hn : 0 < (n : ℝ)) (hg : 0 < 1 - 2 * b) (i : Fin n) :
    cumulative (decay b) n i ^ 2 * lag n i ^ 2 ≤
      ((4 / (1 - 2 * b)) ^ 2 * (n : ℝ) ^ ((1 - 2 * b) / 2)) *
        cumulative (decay ((b + 1 / 2) / 2)) n i ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (lag_square (lag_mem i).1 hg) (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm, mul_assoc, cumulative, cumulative, decay_sq, decay_sq]
  congr 1
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hn,
    Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add, lag]
  congr 1
  ring

namespace Valid

variable (h : Valid b n)
include h

theorem spread_le_power (hg : 0 < 1 - 2 * b) :
    spread b n ≤ 32 * (n : ℝ) ^ (1 - 2 * b) / (1 - 2 * b) ^ 3 := by
  have he := Finset.sum_le_sum (s := univ) (fun i _ => lag_bound h.np hg i)
  rw [← Finset.mul_sum] at he
  have hb := h.nonneg
  have hp := h.np
  refine he.trans ((mul_le_mul_of_nonneg_left
    (cumulative_le_power (by linarith : 0 ≤ (b + 1/2) / 2) (by linarith) h.one)
    (by positivity)).trans_eq ?_)
  rw [show 1 - 2 * ((b + 1 / 2) / 2) = (1 - 2 * b) / 2 by ring,
    mul_div_assoc', mul_assoc, ← Real.rpow_add hp, add_halves]
  field_simp
  ring

theorem spread_bound : spread b n ≤ 360 * info b n * width b n ^ 2 := by
  have hw := h.wp
  have hi := h.ip
  rcases h.gap_or_width with hl | hl
  · have ht (i : Fin n) : lag n i ^ 2 ≤ (6 * width b n) ^ 2 :=
      pow_le_pow_left₀ (lag_mem i).1 ((lag_mem i).2.trans hl) 2
    have he := Finset.sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (ht i) (sq_nonneg (cumulative (decay b) n i)))
    rw [← Finset.sum_mul] at he
    refine he.trans ((mul_le_mul_of_nonneg_right h.info_upper (sq_nonneg _)).trans_eq ?_)
    ring
  have hg := pos_of_mul_pos_left (zero_lt_one.trans_le hl) hw.le
  refine (h.spread_le_power hg).trans ?_
  have hn := h.np
  have he := one_le_pow₀ (n := 3) hl
  rw [mul_pow] at he
  rw [div_le_iff₀ (by positivity), info]
  linarith only [mul_le_mul_of_nonneg_left he
      (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1-2*b)),
    (by positivity : 0 < (n : ℝ) ^ (1-2*b))]

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
