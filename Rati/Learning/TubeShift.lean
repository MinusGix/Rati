/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TubePotential

/-! # Scaling a moving interval in score and information -/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {x y z u v K B a b h d r : ℝ}

variable {f : ℝ → ℝ} {s t : ℝ}

structure Curve (K : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ K
  zero : f 0 = 0
  lip : ∀ x y, |f x - f y| ≤ K * |x - y|

/-- The half width is r/a and the target at information t is r f(t/r²). -/
def value (f : ℝ → ℝ) (K a r s t : ℝ) :=
  exp (penalty K * a ^ 2 * (t / r ^ 2)) * bump (a * (s / r - f (t / r ^ 2)))

theorem value_nonneg (f : ℝ → ℝ) (K a r s t : ℝ) : 0 ≤ value f K a r s t :=
  mul_nonneg (exp_pos _).le (bump_nonneg _)

theorem value_le (hr : 0 < r) (ht : t ≤ r ^ 2) :
    value f K a r s t ≤ exp (penalty K * a ^ 2) := by
  unfold value
  apply le_trans (mul_le_of_le_one_right (exp_pos _).le (bump_le _))
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right
    (mul_nonneg (penalty_nonneg K) (sq_nonneg a)) ((div_le_one (by positivity)).mpr ht))

theorem inside (ha : 0 < a) (hv : 0 < value f K a r s t) :
    |s / r - f (t / r ^ 2)| < 1 / a := by
  rw [value, mul_pos_iff_of_pos_left (exp_pos _), bump_pos, abs_mul, abs_of_pos ha,
    mul_comm] at hv
  exact (lt_div_iff₀ ha).mpr hv

namespace Curve
variable (hf : Curve K f)
include hf

theorem entry (a r : ℝ) : value f K a r 0 0 = 1 := by
  simp only [value, zero_div, hf.zero, sub_zero, mul_zero, exp_zero, bump_zero, mul_one]

theorem shift (ha : 1 ≤ a) (r d t : ℝ) :
    |a * (f ((t + d ^ 2) / r ^ 2) - f (t / r ^ 2))| ≤ K * (a * (d / r)) ^ 2 := by
  have hl := zero_lt_one.trans_le ha
  rw [abs_mul, abs_of_pos hl]
  refine (mul_le_mul_of_nonneg_left (hf.lip _ _) hl.le).trans ?_
  rw [add_div, add_sub_cancel_left, ← div_pow, abs_of_nonneg (sq_nonneg _), mul_pow,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_self_pow₀ ha
    (by decide : (2 : ℕ) ≠ 0)) (sq_nonneg _)) hf.nonneg

theorem pair_of_step (ha : 1 ≤ a) (he : (2 * K + 4) * |a * (d / r)| ≤ 1 / 4)
    (s t : ℝ) :
    2 * value f K a r s t ≤ value f K a r (s + d) (t + d ^ 2) +
      value f K a r (s - d) (t + d ^ 2) := by
  have hh := step hf.nonneg (hf.shift ha r d t) he (a * (s / r - f (t / r ^ 2)))
  have h₁ : a * (s / r - f (t / r ^ 2)) + a * (d / r) -
      a * (f ((t + d ^ 2) / r ^ 2) - f (t / r ^ 2)) =
      a * ((s + d) / r - f ((t + d ^ 2) / r ^ 2)) := by ring
  have h₂ : a * (s / r - f (t / r ^ 2)) - a * (d / r) -
      a * (f ((t + d ^ 2) / r ^ 2) - f (t / r ^ 2)) =
      a * ((s - d) / r - f ((t + d ^ 2) / r ^ 2)) := by ring
  rw [h₁, h₂] at hh
  have h₃ : penalty K * a ^ 2 * ((t + d ^ 2) / r ^ 2) =
      penalty K * a ^ 2 * (t / r ^ 2) + penalty K * (a * (d / r)) ^ 2 := by ring
  unfold value
  rw [← mul_add, h₃, exp_add, mul_assoc (exp _), mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

theorem pair (ha : 1 ≤ a) (hr : 0 < r) (hb : 4 * (2 * K + 4) * a ≤ r)
    (hd : |d| ≤ 1) (s t : ℝ) :
    2 * value f K a r s t ≤ value f K a r (s + d) (t + d ^ 2) +
      value f K a r (s - d) (t + d ^ 2) := by
  have hp := hf.nonneg
  have he : (2 * K + 4) * |a * (d / r)| ≤ 1 / 4 := by
    rw [abs_mul, abs_div, abs_of_pos hr, abs_of_pos (zero_lt_one.trans_le ha),
      ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, div_le_iff₀ hr]
    exact (mul_le_of_le_one_right (by positivity) hd).trans (by linarith only [hb])
  exact hf.pair_of_step ha he s t

end Curve
end Rati.Learning.Tube
