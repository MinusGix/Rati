/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPinSlope

/-!
# Cancellation in the price of a collision

The entropy per unit of flag mass and the singleton slope have the
same logarithmic term, with relative coefficient 1+k. Their difference
is bounded and almost independent of the flag probability.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

/-- Bounded part of the cost of charging a collision. -/
def residualCost (n : Noise) (x : ℝ) := unitCost n x - (1+corr n)*sideSlope n x

variable {n : Noise} {x y : ℝ}

theorem unitCost_eq (n : Noise) {x : ℝ} (p : 0 < x) : x * unitCost n x = markCost n x := by
  rw [unitCost,markCost_eq,mul_div_cancel₀ _ p.ne']

namespace Near
variable (hx : Near n x) (h : High n)
include hx h

theorem residual :
    let b := 1+corr n
    let p := b*(1-log b+information n)
    p - b*corr n*x ≤ residualCost n x ∧
    residualCost n x ≤ p + b * adjustment n x := by
  have b := add_pos zero_lt_one (corr_pos n)
  have t := mul_pos b (hx.pos h)
  have a := entropy_bounds ⟨t.le,(miss_pos n (Ioc_subset_Icc_self (hx.quarter h))).le
    |> sub_nonneg.mp⟩
  rw [envelope_eq,log_mul b.ne' (hx.pos h).ne'] at a
  have eq := unitCost_eq n (hx.pos h)
  rw [markCost] at eq
  simp only [residualCost,sideSlope_eq n (hx.pos h)]
  constructor <;> apply le_of_mul_le_mul_left _ (hx.pos h) <;>
    linarith only [eq,a.1,a.2,mul_le_mul_of_nonneg_left (hx.adjust h).1 t.le]

theorem residual_range : residualCost n x ∈ Icc (0 : ℝ) 1.16 := by
  obtain ⟨a,b⟩ := hx.residual h
  have p := add_pos zero_lt_one (corr_pos n)
  constructor
  · apply le_trans _ a
    have q : 0 ≤ 1 - log (1+corr n) + information n - corr n*x := by
      linarith only [h.log_plus,ln_two.2,info_pos n,hx.small h,
        mul_le_mul_of_nonneg_right h.bound (hx.pos h).le]
    linarith only [mul_nonneg p.le q]
  apply b.trans
  linarith only [mul_log_lower p,mul_le_mul_of_nonneg_left h.cap p.le,
    mul_le_mul_of_nonneg_left (hx.adjust h).2 p.le,h.bound]

theorem residual_diff (hy : Near n y) :
    residualCost n x - residualCost n y ≤ 0.045 := by
  have a : adjustment n x + corr n*y ≤ 0.032 := by
    linarith only [(hx.adjust h).2,mul_le_mul_of_nonneg_right h.bound (hy.pos h).le,hy.small h]
  linarith only [(hx.residual h).2,(hy.residual h).1,h.bound,
    mul_le_mul_of_nonneg_left a (add_pos zero_lt_one (corr_pos n)).le]

theorem unit_lower : 3 ≤ unitCost n x := by
  have a := (hx.residual_range h).1
  unfold residualCost at a
  linarith only [a,(hx.slope h).1,mul_nonneg (corr_pos n).le
    (show 0 ≤ sideSlope n x by linarith only [(hx.slope h).1])]

end Near

end Rati.Condensation.NoisyParity.Masks.Weak
