/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OccupationMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Logarithmic weights for a growing information clock

The squared relative step is at most 1/t. Logarithmic ticks
telescope exactly, so no approximation of the averaging measure
is needed.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}
open Real
variable {m u : ℕ → ℝ}

structure LogClock (t e : ℕ → ℝ) : Prop where
  lower : ∀ i, 2 ≤ t i
  grow : Tendsto t atTop atTop
  step : ∀ i, t (i + 1) = t i * (1 + e i ^ 2)
  bounded : ∀ i, t i * e i ^ 2 ≤ 1

def Controlled (t z : ℕ → ℝ) :=
  ∀ᶠ i in atTop, z i ^ 2 ≤ 3 * log (log (t i))

namespace LogClock
variable (h : LogClock t e)
include h

theorem pos (i : ℕ) : 0 < t i := zero_lt_two.trans_le (h.lower i)
theorem log_pos (i : ℕ) : 0 < log (t i) := Real.log_pos (one_lt_two.trans_le (h.lower i))

theorem mono : Monotone t :=
  monotone_nat_of_le_succ fun i => by
    rw [h.step, mul_add, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (h.pos i).le (sq_nonneg _))

theorem log_top : Tendsto (fun n => log (t n)) atTop atTop := tendsto_log_atTop.comp h.grow

theorem tick_eq (i : ℕ) : tick e i = log (t (i + 1)) - log (t i) := by
  rw [h.step, Real.log_mul (h.pos i).ne' (by positivity), add_sub_cancel_left, tick]

theorem mass_eq (n : ℕ) : mass (tick e) n = log (t n) - log (t 0) := by
  simp only [mass, h.tick_eq]
  exact sum_range_sub (fun i => log (t i)) n

theorem weights : Weights (tick e) := by
  refine ⟨tick_nonneg _, ?_⟩
  simp only [funext h.mass_eq, sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _ h.log_top

theorem tick_ge (i : ℕ) : e i ^ 2 ≤ 2 * tick e i := by
  have he : e i ^ 2 ≤ 1 := (le_mul_of_one_le_left (sq_nonneg _)
    (one_lt_two.le.trans (h.lower i))).trans (h.bounded i)
  have ht := (div_le_iff₀ (by positivity)).mp (tick_bounds e i).1
  linarith only [ht, mul_le_mul_of_nonneg_left he (tick_nonneg e i)]

theorem normalize (hm : Tendsto (fun n => m n / log (t n)) atTop (𝓝 0)) :
    Tendsto (fun n => m n / mass (tick e) n) atTop (𝓝 0) := by
  have he := ((tendsto_const_nhds (x := log (t 0))).div_atTop h.weights.top).add_const 1
  have hs := hm.mul he
  rw [zero_mul] at hs
  refine hs.congr' ?_
  filter_upwards [h.weights.positive] with n hn
  have hp := h.log_pos n
  have hh : log (t 0) + mass (tick e) n = log (t n) := by rw [h.mass_eq]; ring
  field_simp
  linarith only [congrArg (fun x => m n * x) hh]

theorem small_power (hz : Controlled t z) (k : ℕ) :
    Tendsto (fun n => z n ^ k / √(log (t n))) atTop (𝓝 0) := by
  have he := ((isLittleO_log_rpow_rpow_atTop k zero_lt_one).tendsto_div_nhds_zero.comp
    h.log_top).const_mul (3 ^ k)
  simp only [Real.rpow_one, Real.rpow_natCast, mul_zero] at he
  have hs := he.sqrt
  rw [sqrt_zero] at hs
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [hz] with n hn
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, div_pow, sq_sqrt (h.log_pos n).le,
    ← pow_mul, Nat.mul_comm, pow_mul]
  apply sqrt_le_sqrt
  rw [Function.comp_apply, ← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hn k) (h.log_pos _).le

theorem light (hz : Controlled t z) : Small z e := by
  intro k
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
    (h.small_power hz k))
  have hl := h.log_pos n
  have he : |e n| * √(log (t n)) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, sq_abs, sq_sqrt hl.le, one_pow, mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.log_le_self (h.pos n).le) (sq_nonneg _)).trans
      (h.bounded n)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sqrt_pos.mpr hl),
    le_div_iff₀ (sqrt_pos.mpr hl), mul_right_comm]
  exact mul_le_of_le_one_left (abs_nonneg _) he

theorem end_small (hz : Controlled t z) (k : ℕ) :
    Tendsto (fun n => z n ^ k / mass (tick e) n) atTop (𝓝 0) := by
  apply h.normalize
  refine ((h.small_power hz k).div_atTop (tendsto_sqrt_atTop.comp h.log_top)).congr fun n => ?_
  rw [div_div, Function.comp_apply, ← sq, Real.sq_sqrt (h.log_pos n).le]

end LogClock
end Rati.Learning.Occupation
