/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCorrelation
import Rati.Condensation.ParityPinningPrices

/-!
# Marginal value of an extra priority flag

Use *unconditional* flag probabilities x,y (the mask biases are 2x,2y).
The joint slope extends smoothly across the zero axes. Its own derivative
is a positive rational function, and the mixed derivative is a negative
relative entropy. This makes both estimates uniform as the channel
information tends to zero.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority

/-- Silent mass for a priority rule with flag probabilities x and y. -/
def quiet (n : Noise) (x y : ℝ) := 1 - x - (1 - (1+corr n)*x)*y

/-- Negative derivative of the joint cost in the second flag probability.
All logarithms have strictly positive arguments even on the axes. -/
def marginalGain (n : Noise) (x y : ℝ) :=
  let a := 1 - corr n
  let b := 1 + corr n
  information n - b*x*log b - a/2*log (1-a*y) - b*(1/2-x)*log (1-b*y)
    + (1-b*x)*(log (quiet n x y) - log (1-b*x))

variable {n : Noise} {x y : ℝ}

theorem marginal_origin (n : Noise) : marginalGain n 0 0 = information n := by
  simp [marginalGain,quiet]

theorem quiet_pos (n : Noise) (hx : x ∈ Icc (0 : ℝ) (1 / 4))
    (hy : y ∈ Icc (0 : ℝ) (1 / 4)) : 0 < quiet n x y := by
  unfold quiet
  linarith only [hx.2,hy.2,mul_nonneg (mul_nonneg
    (add_pos zero_lt_one (corr_pos n)).le hx.1) hy.1]

theorem miss_pos (n : Noise) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    0 < 1 - (1+corr n)*x := by
  linarith only [hx.2,mul_le_mul_of_nonneg_right (corr_lt n).le hx.1]

theorem miss_low (n : Noise) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    0 < 1 - (1-corr n)*x := by
  linarith only [hx.2,mul_nonneg (corr_pos n).le hx.1]

/-- Cancel the logarithm of the second mark before taking derivatives. -/
theorem marginal_eq (n : Noise) (hx : x ∈ Ioc (0 : ℝ) (1 / 4))
    (hy : y ∈ Ioc (0 : ℝ) (1 / 4)) :
    marginalGain n x y = -slopeR n 0 (2*x) (2*y) := by
  have e := miss_pos n ⟨hx.1.le,hx.2⟩
  have k := add_pos zero_lt_one (corr_pos n)
  have m := sub_pos.mpr (corr_lt n)
  have s : second n.p (2*x) (2*y) = (1-(1+corr n)*x)*y := by
    unfold second corr
    ring
  simp only [marginalGain,slopeR,binSlope,s,quiet]
  rw [info_eq,show n.p*(2*y) = (1-corr n)*y by unfold corr; ring,
    show (1-n.p)*(2*y) = (1+corr n)*y by unfold corr; ring,
    show 2*x/2 = x by ring,
    log_mul k.ne' hy.1.ne',log_mul m.ne' hy.1.ne',log_mul e.ne' hy.1.ne']
  unfold corr
  ring

/-- The gain is increasing in the probability of the flag being varied. -/
theorem marginal_right (n : Noise) (hx : x ∈ Icc (0 : ℝ) (1 / 4))
    (hy : y ∈ Icc (0 : ℝ) (1 / 4)) :
    HasDerivAt (marginalGain n x)
      (corr n ^ 2 * (1-2*x) /
        ((1-(1-corr n)*y)*(1-(1+corr n)*y)*quiet n x y)) y := by
  have l := miss_low n hy
  have r := miss_pos n hy
  have p := quiet_pos n hx hy
  let a := 1-corr n
  let b := 1+corr n
  let z := information n - b*x*log b
  have d := hasDerivAt_id' y
  have da := ((((d.const_mul a).const_sub 1).log l.ne').const_mul (a/2)).const_sub z
  have db := (((d.const_mul b).const_sub 1).log r.ne').const_mul (b*(1/2-x))
  have dt : HasDerivAt (quiet n x) (-((1-b*x)*1)) y :=
    (d.const_mul (1-b*x)).const_sub (1-x)
  have dc := (((dt.log p.ne').sub_const (log (1-b*x))).const_mul (1-b*x))
  refine ((da.sub db).add dc).congr_deriv ?_
  change -(a/2 * (-(a*1)/(1-a*y))) - b*(1/2-x)*(-(b*1)/(1-b*y)) +
      (1-b*x)*(-((1-b*x)*1)/quiet n x y) =
    corr n ^ 2 * (1-2*x) / ((1-a*y)*(1-b*y)*quiet n x y)
  unfold a b
  have r' : 0 < 1-y*(1+corr n) := by rw [mul_comm]; exact r
  field_simp
  unfold quiet
  ring

/-- Increasing the other flag decreases the marginal gain. The magnitude
is the unnormalized divergence of b from the density w. -/
theorem marginal_left (n : Noise) (hx : x ∈ Icc (0 : ℝ) (1 / 4))
    (hy : y ∈ Icc (0 : ℝ) (1 / 4)) :
    let b := 1 + corr n
    let w := (1-b*x)*(1-b*y) / quiet n x y
    HasDerivAt (fun z => marginalGain n z y) (b * log (w/b) + b - w) x := by
  have l := miss_pos n hx
  have r := miss_pos n hy
  have p := quiet_pos n hx hy
  have bp := add_pos zero_lt_one (corr_pos n)
  let a := 1-corr n
  let b := 1+corr n
  have d := hasDerivAt_id' x
  have da := (((d.const_mul b).mul_const (log b)).const_sub (information n)).sub_const
    (a/2*log (1-a*y))
  have db := ((d.const_sub (1/2)).const_mul b).mul_const (log (1-b*y))
  have m := (d.const_mul b).const_sub 1
  have dt : HasDerivAt (fun z => quiet n z y) (-1 - -(b*1)*y) x :=
    (d.const_sub 1).sub (m.mul_const y)
  have dc := m.mul ((dt.log p.ne').sub (m.log l.ne'))
  refine ((da.sub db).add dc).congr_deriv ?_
  simp only [Pi.sub_apply]
  unfold b
  rw [log_div (div_pos (mul_pos l r) p).ne' bp.ne',
    log_div (mul_pos l r).ne' p.ne',log_mul l.ne' r.ne']
  field_simp
  ring

end Rati.Condensation.NoisyParity.Masks.Weak
