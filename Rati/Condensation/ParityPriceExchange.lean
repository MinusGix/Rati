/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPriceDifference

/-!
# Combining the singleton and joint budgets

The stationary prices let the two collision variances pay for the
choice of priority. The two hidden masses use disjoint parts of the
erasure budget. No remainder independent of the deviations is needed.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {x y α β a b u z v w e r s f A B J : ℝ}

private theorem exchange (h : High n) (hx : Near n x) (hy : Near n y)
    (p : Stationary n x y α β) (ha : 0 ≤ a) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hv : 0 ≤ v) (hw : 0 ≤ w)
    (total : a + b = x * y + u - z) (balance : a ≤ 2 * (v + w) + 3 * u + 2 * z) :
    0.25*z + 0.09 * pinMass n * (v+w+u) ≤
      0.5*z + α * (a * unitCost n y + 0.6*v) + β * ((b-x*y)*unitCost n x + 0.6*w) := by
  have q := (p.pos h hy).le
  have g := p.unit_price h hx hy
  have extra : 0.1 * α * (v+w+u) ≤
      0.25*z + α * (a * unitCost n y + 0.6*v) + β * ((b-x*y)*unitCost n x + 0.6*w) := by
    have cost : β * unitCost n x + 0.44 * α ≤ 0.25 := by
      linarith only [g.2,p.cap h hy]
    linarith only [congrArg (· * (β*unitCost n x)) total,mul_le_mul_of_nonneg_right balance q,
      mul_le_mul_of_nonneg_right (p.difference h hx hy) ha,
      mul_le_mul_of_nonneg_right g.1 hu,mul_le_mul_of_nonneg_right cost hz,
      mul_le_mul_of_nonneg_right (p.second h hx hy).1 hw,
      mul_nonneg q hv,mul_nonneg q hw,mul_nonneg q hu]
  linarith only [extra,mul_le_mul_of_nonneg_right (p.lower h hy)
    (add_nonneg (add_nonneg hv hw) hu)]

private theorem pay_errors (h : High n) (hx : Near n x) (hy : Near n y)
    (p : Stationary n x y α β) (hr : 0 ≤ r) (hs : 0 ≤ s) (hf : 0 ≤ f)
    (hidden : r + s ≤ f) :
    0.02 * f ≤ 0.45 * f - α * (lossFactor y * r) - β * (lossFactor x * s) := by
  linarith only [hidden,hf,mul_le_mul_of_nonneg_right (p.hidden_first h hy) hr,
    mul_le_mul_of_nonneg_right (p.hidden_second h hx hy) hs]

theorem priced_regret (h : High n) (hx : Near n x) (hy : Near n y)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hz : 0 ≤ z) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hr : 0 ≤ r) (hs : 0 ≤ s) (hidden : r + s ≤ f)
    (total : a + b = x * y + u - z) (balance : a ≤ 2 * (v + w) + 3 * u + 2 * z)
    (left : side n.p (2 * y) - (x * y - a) * unitCost n y + 0.6 * v - lossFactor y * r ≤ A)
    (right : side n.p (2 * x) - (y * x - b) * unitCost n x + 0.6 * w - lossFactor x * s ≤ B)
    (both : joint n.p (2 * x) (2 * y) + 0.02 * e + 0.45 * f + 0.5 * z ≤ J) :
    pinScore n + (e+f)/100 + z/8 + pinMass n * (v+w+u)/16 ≤ max (max A B) J := by
  obtain ⟨α,β,p⟩ := stationary_exists h hx hy
  have l := p.pos h hy
  have m := p.pos_second h hx hy
  have base := p.comparison h hx hy l.le m.le
  rw [left_eq,← unitCost_eq n (hy.pos h)] at base
  let M := max (max A B) J
  have d : 0.02 * (e+f) + 0.25*z + 0.09 * pinMass n * (v+w+u) ≤
      (1+α+β)*(M-pinScore n) := by
    have xa : A ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have xb : B ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have xj : J ≤ M := le_max_right _ _
    linarith only [base,exchange h hx hy p ha hu hz hv hw total balance,
      pay_errors h hx hy p hr hs hf hidden,mul_le_mul_of_nonneg_left (left.trans xa) l.le,
      mul_le_mul_of_nonneg_left (right.trans xb) m.le,both,xj]
  have non := mul_nonneg h.pinMass_pos.le (add_nonneg (add_nonneg hv hw) hu)
  have mt : 0 ≤ M - pinScore n := nonneg_of_mul_nonneg_right (le_trans
    (by linarith only [he,hf,hz,non]) d) (by linarith only [l,m])
  have top : 1+α+β ≤ 1.05 := by linarith only [p.cap h hy,(p.second h hx hy).2]
  change _ ≤ M
  linarith only [d,mul_le_mul_of_nonneg_right top mt,non,he,hf,hz]

end Rati.Condensation.NoisyParity.Masks.Weak
