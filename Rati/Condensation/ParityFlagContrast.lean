/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagRates

/-!
# The cost of changing an agreement into a disagreement

The uncorrected part of the gap has two first-order cancellations.
Pairing the logarithms leaves a cubic term in the correlation. Pairing
the silence costs removes the linear terms in the widths.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
open Real Set Rati.Learning

variable {k x y α β : ℝ} {n : Noise}

private def gap (t : ℝ) :=
  2*t - t^3/3 - ((1+t)*log (1+t) - (1-t)*log (1-t))

private theorem gap_deriv (h : k ∈ Ico (0 : ℝ) 1) :
    HasDerivAt gap (rem (k^2)) k := by
  have d := hasDerivAt_id' k
  have p := d.const_add 1
  have m := d.const_sub 1
  have a := sub_pos.mpr h.2
  have b := add_pos_of_pos_of_nonneg zero_lt_one h.1
  refine (((d.const_mul 2).sub ((d.pow 3).div_const 3)).sub
    ((p.mul (p.log b.ne')).sub (m.mul (m.log a.ne')))).congr_deriv ?_
  rw [rem,show 1-k^2 = (1+k)*(1-k) by ring,log_mul b.ne' a.ne']
  field_simp
  ring

theorem gap_log (hk : k ∈ Ico (0 : ℝ) 1) :
    (1+k)*log (1+k) - (1-k)*log (1-k) ≤ 2*k*(1-k^2/6) := by
  have h : gap 0 ≤ gap k := by
    apply increasing hk.1
    intro t ht
    have lt := ht.2.trans_lt hk.2
    exact ⟨_,gap_deriv ⟨ht.1,lt⟩,rem_nonneg (by nlinarith [ht.1])⟩
  rw [show gap 0 = 0 by simp [gap],gap] at h
  linarith only [h]

def charge (b z : ℝ) := b^3 * z^2 / 2

private theorem gap_loss (n : Noise) (hx : x ∈ Ioc (0 : ℝ) (1 / 4)) :
    let k := corr n
    let a := 1-k
    let b := 1+k
    2*k*(1-x) - charge b x ≤ b*meanLoss (b*x) - a*meanLoss (a*x) := by
  have a := sub_pos.mpr (corr_lt n)
  have b := add_pos zero_lt_one (corr_pos n)
  have l := (meanLoss_bounds (mul_pos b hx.1)
    (sub_pos.mp (miss_pos n ⟨hx.1.le,hx.2⟩))).1
  have u := (meanLoss_bounds (mul_pos a hx.1)
    (sub_pos.mp (miss_low n ⟨hx.1.le,hx.2⟩))).2
  simp only [charge]
  linarith only [mul_le_mul_of_nonneg_left l b.le,mul_le_mul_of_nonneg_left u a.le]

private theorem gap_per (n : Noise) (hy : y ∈ Ioc (0 : ℝ) (1 / 4)) :
    let k := corr n
    let a := 1-k
    let b := 1+k
    2*k*(k^2/6-y+sideSlope n y+information n+adjustment n y) - charge b y ≤
      b*per (b*y) - a*per (a*y) := by
  have a := sub_pos.mpr (corr_lt n)
  have b := add_pos zero_lt_one (corr_pos n)
  dsimp only
  rw [sideSlope_eq n hy.1,per_eq (mul_pos b hy.1),per_eq (mul_pos a hy.1),
    log_mul b.ne' hy.1.ne',log_mul a.ne' hy.1.ne']
  linarith only [gap_loss n hy,gap_log ⟨(corr_pos n).le,corr_lt n⟩]

def principal (k x y : ℝ) :=
  let b := 1+k
  2*k*(k^2/6-b*x*y) - charge b x - charge b y

private def basic (K x y g : ℝ) :=
  g * (meanLoss (g*x) + meanLoss (g*y) - K - log g)

private theorem gap_basic (n : Noise) (hx : x ∈ Ioc (0 : ℝ) (1 / 4))
    (hy : y ∈ Ioc (0 : ℝ) (1 / 4)) :
    let k := corr n
    let K := 1 + log (silence n.p x y)
    principal k x y ≤ basic K x y (1+k) - basic K x y (1-k) := by
  have h : silence n.p x y = 1-x-y+(1+corr n)*x*y := by unfold silence corr; ring
  have pos : 0 < silence n.p x y := by
    rw [h]
    linarith only [hx.2,hy.2,mul_pos
      (mul_pos (add_pos zero_lt_one (corr_pos n)) hx.1) hy.1]
  have t := log_le_sub_one_of_pos pos
  rw [h] at t
  simp only [principal,basic,h]
  linarith only [gap_loss n hx,gap_loss n hy,gap_log ⟨(corr_pos n).le,corr_lt n⟩,
    mul_le_mul_of_nonneg_left t (corr_pos n).le]

/-- A lower bound with just one copy of the channel information outside
the corrections. The leading factor can have either sign. -/
def contrast (n : Noise) (x y α β : ℝ) :=
  let k := corr n
  let a := 1-k
  let b := 1+k
  principal k x y + α * (2*k*(k^2/6-y) - charge b y) +
    (2*k-a)*information n +
    2*k*(increment n (pinMass n) y +
      α*(pinMass n * markSlope n y + information n + adjustment n y)) -
    a*(increment n y x + α*markCost n y + β*correction n x a)

theorem contrast_le (stat : Stationary n x y α β) (ha : 0 ≤ α)
    (hx : x ∈ Ioc (0 : ℝ) (1 / 4)) (hy : y ∈ Ioc (0 : ℝ) (1 / 4)) :
    let k := corr n
    let K := 1 + log (silence n.p x y)
    contrast n x y α β ≤
      combined K x y α β (1+k) - toll β (1+k) x - combined K x y α β (1-k) := by
  have a := sub_pos.mpr (corr_lt n)
  have c := column_rate stat
  have r := row_rate stat
  have j := gap_basic n hx hy
  have t := mul_le_mul_of_nonneg_left (gap_per n hy) ha
  simp only [columnCost,rowCost,basic] at c r j
  dsimp only
  rw [combined_eq,combined_eq,toll_rate n a hx.1]
  simp only [contrast,toll]
  linarith only [j,t,congrArg (fun z => (1-corr n)*z) c,congrArg (fun z => 2*corr n*z) r]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
