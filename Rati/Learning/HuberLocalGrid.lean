/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.HuberGrid
import Rati.Learning.HuberStep

/-! # A finite grid for thin bands on bounded time intervals

On the interval from k to 2k the mesh 1/k in standardized units
is fine enough to charge a band of raw width 1/(log t)² to one
smoothed absolute value with fixed width 3/(log k)².
-/

noncomputable section
namespace Rati.Learning.Huber
open Filter Real Set
open scoped Topology

variable {a b s d t u x y : ℝ} {k m i j n C : ℕ}

def thin (s t a : ℝ) := log t ^ 2 * |s - a * √t| ≤ 1

def radius (k : ℕ) := 3 / log k ^ 2

structure Fine (k : ℕ) : Prop where
  large : 2 ≤ (k : ℝ)
  logs : 3 ≤ log k
  small : 2 * log k ^ 2 ≤ √k

theorem eventually_fine : ∀ᶠ k in atTop, Fine k := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num :
    (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  simp only [← sqrt_eq_rpow, rpow_ofNat] at hh
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 3),
    (hh.comp tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk hl hu
  refine ⟨hk, hl, ?_⟩
  have hp : 0 < (k : ℝ) := zero_lt_two.trans_le hk
  have he := (div_le_iff₀ (sqrt_pos.mpr hp)).mp hu
  linarith only [he]

theorem local_grid (C : ℕ) :
    ∀ᶠ t : ℝ in atTop, Fine ⌊t⌋₊ ∧ t + C ≤ 2 * (⌊t⌋₊ : ℝ) := by
  filter_upwards [tendsto_nat_floor_atTop.eventually eventually_fine,
    eventually_ge_atTop ((C : ℝ) + 2)] with t ht hh
  exact ⟨ht, by linarith only [hh, Nat.lt_floor_add_one t]⟩

namespace Fine
variable (h : Fine k)
include h

theorem pos : 0 < (k : ℝ) := zero_lt_two.trans_le h.large

theorem log_pos : 0 < log k := by linarith only [h.logs]

theorem radius_pos : 0 < radius k := div_pos (by norm_num) (sq_pos_of_pos h.log_pos)

theorem logs_le (ht : 0 < t) (hu : t ≤ 2 * (k : ℝ)) : log t ≤ 2 * log k := by
  rw [two_mul, ← log_mul h.pos.ne' h.pos.ne']
  exact log_le_log ht (hu.trans (mul_le_mul_of_nonneg_right h.large h.pos.le))

theorem bound (ht : (k : ℝ) ≤ t) (hu : t ≤ 2 * (k : ℝ))
    (hs : |s / √t| ≤ log t) (ha : thin s t a) : |a| ≤ 3 * log k := by
  have hp := h.pos.trans_le ht
  have hl := h.logs.trans (log_le_log h.pos ht)
  have hx : |s - a * √t| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_pow₀ (show 1 ≤ log t by linarith only [hl]) (n := 2))).trans ha
  have hv : |s / √t - a| ≤ 1 := by
    rw [div_sub' (sqrt_pos.mpr hp).ne', mul_comm (√t), abs_div, abs_of_pos (sqrt_pos.mpr hp)]
    exact (div_le_one (sqrt_pos.mpr hp)).mpr
      (hx.trans (one_le_sqrt.mpr (one_lt_two.le.trans (h.large.trans ht))))
  have he := abs_sub_abs_le_abs_sub a (s / √t)
  rw [abs_sub_comm] at he
  linarith only [he, hv, hs, h.logs, h.logs_le hp hu]

theorem point (ha : |a| ≤ 3 * log k) :
    ∃ m < (k + 1) ^ 2, |a - center k m| ≤ 1 / (k : ℝ) ∧ |center k m| ≤ 4 * log k := by
  have hl := sqrt_le_self_iff.mpr (Or.inr (one_lt_two.le.trans h.large))
  have hh : |a| ≤ (k : ℝ) / 2 := by nlinarith only [ha, h.logs, h.small, hl]
  obtain ⟨m, hm, he⟩ := grid_point h.pos hh
  have hv := abs_sub_abs_le_abs_sub (center k m) a
  rw [abs_sub_comm] at hv
  have hu := (div_le_one h.pos).mpr (one_lt_two.le.trans h.large)
  exact ⟨m, hm, he, by linarith only [hv, he, hu, ha, h.logs]⟩

theorem captures (ht : (k : ℝ) ≤ t) (hu : t ≤ 2 * (k : ℝ)) (ha : thin s t a)
    (hb : |a - b| ≤ 1 / (k : ℝ)) (hd : log t ^ 2 * |d| ≤ 1) :
    gain (radius k) (s - b * √t) d = d ^ 2 := by
  have hp := h.pos.trans_le ht
  have hl := pow_le_pow_left₀ h.log_pos.le (log_le_log h.pos ht) 2
  have he : √t ≤ 2 * √k := by
    rw [← sq_le_sq₀ (sqrt_nonneg _) (by positivity), sq_sqrt hp.le, mul_pow, sq_sqrt h.pos.le]
    linarith only [hu, h.pos]
  have hw : log k ^ 2 * |(a - b) * √t| ≤ 1 := by
    rw [abs_mul, abs_of_pos (sqrt_pos.mpr hp)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hb he (sqrt_nonneg _)
      (by have := h.pos; positivity)) (sq_nonneg _)).trans ?_
    have hx := mul_le_mul_of_nonneg_right h.small (sqrt_nonneg (k : ℝ))
    rw [mul_self_sqrt h.pos.le] at hx
    have := h.pos
    field_simp
    linarith only [hx]
  have hv : |s - b * √t| ≤ |s - a * √t| + |(a - b) * √t| := by
    convert abs_add_le (s - a * √t) ((a - b) * √t) using 2
    ring
  apply ite_eq_left
  rw [radius, le_div_iff₀ (sq_pos_of_pos h.log_pos)]
  unfold thin at ha
  linarith only [hw, mul_le_mul_of_nonneg_left hv (sq_nonneg (log k)),
    mul_le_mul_of_nonneg_right hl (abs_nonneg (s - a * √t)), ha,
    mul_le_mul_of_nonneg_right hl (abs_nonneg d), hd]

end Fine
end Rati.Learning.Huber
