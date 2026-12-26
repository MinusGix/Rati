/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityStationary

/-!
# Comparing the two exact singleton prices

The change in joint slope is small *relative to the price*. The
stationary equations then compare the prices themselves and cancel
the singular terms in the two priced collision costs.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

variable {n : Noise} {x y α β : ℝ}

namespace Stationary
variable (p : Stationary n x y α β) (h : High n) (hx : Near n x) (hy : Near n y)
include p h hy

theorem pos : 0 < α := by
  have i := info_pos n
  have a := gain_floor h ((Near.of_pin n).bounds h) (hy.bounds h)
  exact pos_of_mul_pos_left (p.right.trans_gt (lt_of_lt_of_le (by positivity) a))
    (by linarith only [hy.right_slope h])

theorem cap : α ≤ 0.024 := by
  linarith only [mul_le_mul_of_nonneg_left (hy.right_slope h) (p.pos h hy).le,
    p.right,(Near.of_pin n).gain_upper h hy,h.cap]

include hx

private theorem relative_gain :
    |marginalGain n y x - marginalGain n (pinMass n) y| ≤ 0.03 * α := by
  have a := (p.pos h hy).le
  have g := gain_floor h ((Near.of_pin n).bounds h) (hy.bounds h)
  have m : 0.97 * information n ≤ α * -log y := by
    linarith only [p.right,g,mul_le_mul_of_nonneg_left (hy.slope h).2.2 a,
      mul_nonneg (mul_nonneg a h.pinMass_pos.le) (hy.mark_slope h).1]
  refine (hx.gap h hy).trans ?_
  linarith only [mul_le_mul_of_nonneg_right m (sq_nonneg (pinMass n)),
    mul_le_mul_of_nonneg_right (hy.log_mass h) (mul_nonneg a h.pinMass_pos.le),
    mul_le_mul_of_nonneg_left h.pinMass_small a,a]

theorem relative : |β - α| ≤ 0.065 * α := by
  have a := (p.pos h hy).le
  have slope := hx.slope_diff h hy
  have q := (hx.slope h).1
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ (show 0 < sideSlope n x by linarith only [q]) <;>
    linarith only [p.right,p.left,a,(abs_le.mp (p.relative_gain h hx hy)).1,
      (abs_le.mp (p.relative_gain h hx hy)).2,mul_le_mul_of_nonneg_left q a,
      mul_le_mul_of_nonneg_left (abs_le.mp slope).1 a,
      mul_le_mul_of_nonneg_left (abs_le.mp slope).2 a,
      mul_le_mul_of_nonneg_left (abs_le.mp (hy.mark_residual h)).1 a,
      mul_le_mul_of_nonneg_left (abs_le.mp (hy.mark_residual h)).2 a]

theorem second : 0.935 * α ≤ β ∧ β ≤ 0.026 := by
  obtain ⟨a,b⟩ := abs_le.mp (p.relative h hx hy)
  constructor <;> linarith only [a,b,p.cap h hy]

theorem pos_second : 0 < β := by
  linarith only [(p.second h hx hy).1,p.pos h hy]

/-- Transferring the charge for a collision costs at most 22% of the
first singleton price per unit of product mass. -/
theorem difference : β * unitCost n x - α * unitCost n y ≤ 0.22 * α := by
  have a := (p.pos h hy).le
  have b := add_pos zero_lt_one (corr_pos n)
  have e : β*sideSlope n x - α*sideSlope n y ≤ 0.068 * α := by
    linarith only [p.left,p.right,(abs_le.mp (p.relative_gain h hx hy)).2,
      mul_le_mul_of_nonneg_left (abs_le.mp (hy.mark_residual h)).2 a]
  have r := hx.residual_range h
  have c : (β - α)*residualCost n x ≤ 0.065*α*1.16 :=
    (mul_le_mul_of_nonneg_right (abs_le.mp (p.relative h hx hy)).2 r.1).trans
      (mul_le_mul_of_nonneg_left r.2 (by positivity))
  have d := mul_le_mul_of_nonneg_left (hx.residual_diff h hy) a
  unfold residualCost at c d
  linarith only [c,d,mul_le_mul_of_nonneg_left e b.le,mul_le_mul_of_nonneg_right h.bound a,a]

private theorem side_price : β * sideSlope n x ≤ 0.092 := by
  linarith only [p.left,hy.gain_upper h hx,h.cap,p.cap h hy,
    mul_le_mul_of_nonneg_left (hy.mark_upper h) (p.pos h hy).le]

theorem unit_price : α ≤ β * unitCost n x ∧ β * unitCost n x ≤ 0.17 := by
  have a := (p.pos_second h hx hy).le
  constructor
  · linarith only [(p.second h hx hy).1,p.pos h hy,
      mul_le_mul_of_nonneg_left (hx.unit_lower h) a]
  have b := mul_le_mul_of_nonneg_left (hx.residual_range h).2 a
  unfold residualCost at b
  linarith only [b,(p.second h hx hy).2,h.bound,
    mul_le_mul_of_nonneg_left (p.side_price h hx hy) (add_pos zero_lt_one (corr_pos n)).le]

omit hx in
theorem hidden_first : α * lossFactor y ≤ 0.15 := by
  have a := (p.pos h hy).le
  unfold lossFactor
  linarith only [p.right,(Near.of_pin n).gain_upper h hy,h.cap,p.cap h hy,
    mul_le_mul_of_nonneg_left (hy.slope h).2.1 a,mul_le_mul_of_nonneg_left (hy.mark_slope h).2 a]

theorem hidden_second : β * lossFactor x ≤ 0.15 := by
  unfold lossFactor
  linarith only [p.side_price h hx hy,(p.second h hx hy).2,
    mul_le_mul_of_nonneg_left (hx.slope h).2.1 (p.pos_second h hx hy).le]

end Stationary

/-- The uniform scale in the regret term can be taken to be the first
pinned probability itself. -/
theorem Stationary.lower (p : Stationary n x y α β) (h : High n) (hy : Near n y) :
    0.9 * pinMass n ≤ α := by
  have u := h.pinMass_pos
  have l : -log y ≤ -log (pinMass n) + 0.15 := by
    linarith only [(abs_le.mp ((Near.of_pin n).log_diff h hy)).2]
  have f := h.side_floor ((Near.of_pin n).quarter h)
  have a : pinMass n * sideSlope n y ≤ information n := by
    have b : sideSlope n y ≤ 1 - log (pinMass n) - information n - 1.16*pinMass n := by
      linarith only [(hy.slope h).2.2,l,h.pinMass_small,h.cap]
    exact (mul_le_mul_of_nonneg_left b u.le).trans (f.trans
      (h.pinMass_cost.trans_le h.pin_lt.le))
  apply le_of_mul_le_mul_right _
    (show 0 < sideSlope n y - pinMass n * markSlope n y by linarith only [hy.right_slope h])
  linarith only [p.right,a,gain_floor h ((Near.of_pin n).bounds h) (hy.bounds h),info_pos n,
    mul_nonneg (sq_nonneg (pinMass n)) (hy.mark_slope h).1]

end Rati.Condensation.NoisyParity.Masks.Weak
