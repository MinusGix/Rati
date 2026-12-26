/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPrices

/-!
# Paying for the choice of priority

Here a,b are the masses in the intersection charged by the two readers,
u,z the masses charged twice and not at all, and v,w the two conditional
variances. All are measured under the product of the report marginals.
The order places the smaller of a,b first.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {x y t α β a b u z v w e A B J : ℝ}

private theorem exchange (h : VeryHigh n) (hx : Close n x) (hy : Close n y)
    (l : Priced n α) (r : Priced n β) (ha : 0 ≤ a) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (he : 0 ≤ e)
    (total : a + b = x * y + u - z) (balance : a ≤ 2 * (v + w) + 3 * u + 2 * z) :
    e/64 + z/2 + price n * (v+w+u)/16 ≤
      e/32 + z + α * (a * unitCost n y + 5*v/8 - 4*depth n*e) +
        β * ((b-x*y)*unitCost n x + 5*w/8 - 4*depth n*e) := by
  have p := (price_pos n).le
  have du : price n ≤ β * unitCost n x := (r.charge_mem h hx).1
  have dz := (r.charge_mem h hx).2
  have da : -(price n / 4) ≤ α * unitCost n y - β * unitCost n x := by
    linarith only [(abs_le.mp (l.charge h hy)).1,(abs_le.mp (r.charge h hx)).2]
  have de : 4 * depth n * (α + β) ≤ 1/64 := by
    linarith only [mul_le_mul_of_nonneg_right (l.range h).2 (depth_pos n).le,
      mul_le_mul_of_nonneg_right (r.range h).2 (depth_pos n).le,price_depth n,h.tiny]
  have f : price n / 2 + 3 * information n ≤ 1/2 := by
    linarith only [h.price_info,h.tiny]
  linarith only [congrArg (· * (β*unitCost n x)) total, mul_le_mul_of_nonneg_right balance p,
    mul_le_mul_of_nonneg_right da ha, mul_le_mul_of_nonneg_right du hu,
    mul_le_mul_of_nonneg_right dz hz, mul_le_mul_of_nonneg_right de he,
    mul_le_mul_of_nonneg_right f hz,
    mul_le_mul_of_nonneg_right (l.range h).1 hv, mul_le_mul_of_nonneg_right (r.range h).1 hw,
    mul_nonneg p hu,mul_nonneg p hv,mul_nonneg p hw]

/-- Nonzero errors, missed charges or mixed assignments are costly even
for a competitor arbitrarily close to the optimum. -/
theorem comparison (h : VeryHigh n) (root : Pinned n t) (hx : Close n x) (hy : Close n y)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hz : 0 ≤ z) (hv : 0 ≤ v) (hw : 0 ≤ w) (he : 0 ≤ e)
    (total : a + b = x * y + u - z) (balance : a ≤ 2 * (v + w) + 3 * u + 2 * z)
    (left : side n.p (2 * y) - (x * y - a) * unitCost n y + 5 * v / 8 - 4 * depth n * e ≤ A)
    (right : side n.p (2 * x) - (y * x - b) * unitCost n x + 5 * w / 8 - 4 * depth n * e ≤ B)
    (both : joint n.p (2 * x) (2 * y) + e / 32 + z ≤ J) :
    t + e/128 + z/4 + price n * (v+w+u)/32 ≤ max (max A B) J := by
  obtain ⟨α,β,l,r,base⟩ := prices h root hx hy
  have rate : y * unitCost n y = binEntropy ((1-n.p)*(2*y)) := mul_div_cancel₀ _ hy.pos.ne'
  have start : side n.p (2*y) - x*y*unitCost n y = Priority.left n.p (2*x) (2*y) := by
    rw [mul_assoc,rate,side,Priority.left]
    ring
  have tail := exchange h hx hy l r ha hu hz hv hw he total balance
  let m := max (max A B) J
  have d : e/64 + z/2 + price n * (v+w+u)/16 ≤ (1+α+β)*(m-t) := by
    rw [← start] at base
    have xa : A ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have xb : B ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have xj : J ≤ m := le_max_right _ _
    linarith only [base,tail,
      mul_le_mul_of_nonneg_left (left.trans xa) (l.pos h).le,
      mul_le_mul_of_nonneg_left (right.trans xb) (r.pos h).le,both,xj]
  have non := mul_nonneg (price_pos n).le (add_nonneg (add_nonneg hv hw) hu)
  have mt : 0 ≤ m-t := nonneg_of_mul_nonneg_right (le_trans
    (by linarith only [he,hz,non]) d) (by linarith only [l.pos h,r.pos h])
  have lim : 1+α+β ≤ 2 := by
    linarith only [(l.range h).2,(r.range h).2,h.price_info,h.tiny]
  change _ ≤ m
  linarith only [d,mul_le_mul_of_nonneg_right lim mt]

end Rati.Condensation.NoisyParity.Masks.Weak
