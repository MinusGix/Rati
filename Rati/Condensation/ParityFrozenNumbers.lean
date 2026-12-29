/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenLaw

/-!
# Constants for comparing the fixed gate and ordered records

Both rows are affine in the unknown noise. In a pair of noise
levels only their midpoint affects the ratio of discriminations.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

/-- Fraction of gate samples needed by the simulator. -/
def keep := star.q * star.r

theorem q_box : star.q ∈ Icc (0.12673699 : ℝ) 0.12673700 := by
  have h := Trial.peak_marks_precise.1
  constructor <;> linarith only [h.1, h.2]

theorem r_box : star.r ∈ Icc (0.14718598 : ℝ) 0.14718599 := by
  have h := Trial.peak_marks_precise.2
  constructor <;> linarith only [h.1, h.2]

theorem keep_box : keep ∈ Icc (0.01865390 : ℝ) 0.01865392 := by
  have hq : 0 ≤ star.q := by linarith only [q_box.1]
  have hr : 0 ≤ star.r := by linarith only [r_box.1]
  constructor
  · exact le_trans (by norm_num)
      (mul_le_mul q_box.1 r_box.1 (by norm_num) hq)
  exact (mul_le_mul q_box.2 r_box.2 hr (by norm_num)).trans (by norm_num)

def slope := keep ^ 2 * (2 - star.q)

def secondMass (t : ℝ) := star.r - keep + keep * t

/-- Twice the product of the two nonconstant denominators
in the discrimination of the announcement laws. -/
def scale (t : ℝ) := 2 * secondMass t * (2 - star.q - secondMass t)

theorem slope_box : slope ∈ Icc (0.000651835 : ℝ) 0.000651838 := by
  have hk : 0 ≤ keep := by linarith only [keep_box.1]
  have he : 0 ≤ 2 - star.q := by linarith only [q_box.2]
  have h₁ := pow_le_pow_left₀ (by norm_num) keep_box.1 2
  have h₂ := pow_le_pow_left₀ hk keep_box.2 2
  constructor
  · exact le_trans (by norm_num)
      (mul_le_mul h₁ (sub_le_sub_left q_box.2 2) (by norm_num) (sq_nonneg _))
  exact (mul_le_mul h₂ (sub_le_sub_left q_box.1 2) he (by norm_num)).trans (by norm_num)

variable {t u : ℝ}

theorem mass_box (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    secondMass t ∈ Icc (0.128532 : ℝ) 0.13786 := by
  have hk : 0 ≤ keep := by linarith only [keep_box.1]
  unfold secondMass
  constructor
  · linarith only [r_box.1, keep_box.2, mul_nonneg hk ht.1]
  linarith only [r_box.2, keep_box.1, mul_le_mul_of_nonneg_left ht.2 hk]

theorem scale_mono : MonotoneOn scale (Icc (0 : ℝ) (1 / 2)) := by
  intro t ht u hu htu
  have he : 0 ≤ secondMass u - secondMass t := by
    unfold secondMass
    linarith only [mul_le_mul_of_nonneg_left htu (show 0 ≤ keep by linarith only [keep_box.1])]
  have hp : 0 ≤ 2 - star.q - secondMass u - secondMass t := by
    linarith only [q_box.2, (mass_box ht).2, (mass_box hu).2]
  unfold scale
  linarith only [mul_nonneg he hp]

theorem scale_box (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    688 * slope < scale t ∧ scale t < 979 * (3/4) * slope := by
  have z : (0 : ℝ) ∈ Icc 0 (1 / 2) := by constructor <;> norm_num
  have h : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) := by constructor <;> norm_num
  constructor
  · refine lt_of_lt_of_le ?_ (scale_mono z ht ht.1)
    have h₁ : 1.74473 ≤ 2 - star.q - secondMass 0 := by
      unfold secondMass
      linarith only [q_box.2, r_box.2, keep_box.1]
    unfold scale
    linarith only [slope_box.2, mul_le_mul (mass_box z).1 h₁ (by norm_num)
      (show 0 ≤ secondMass 0 by linarith only [(mass_box z).1])]
  refine lt_of_le_of_lt (scale_mono ht h ht.2) ?_
  have h₂ : 2 - star.q - secondMass (1 / 2) ≤ 1.73541 := by
    unfold secondMass
    linarith only [q_box.1, r_box.1, keep_box.2]
  have hp : 0 ≤ 2 - star.q - secondMass (1 / 2) := by linarith only [q_box.2, (mass_box h).2]
  unfold scale
  linarith only [slope_box.1, mul_le_mul (mass_box h).2 h₂ hp (by norm_num)]

theorem scale_center :
    702 * slope < scale star.p ∧ scale star.p < 703 * slope := by
  have ht : 0 ≤ star.p := by linarith only [Trial.peak_short.2.1]
  have hh := mul_le_mul keep_box.1 Trial.peak_short.2.1 (by norm_num)
    (show 0 ≤ keep by linarith only [keep_box.1])
  have hh' := mul_le_mul keep_box.2 Trial.peak_short.2.2 ht (by norm_num)
  have hc : secondMass star.p ∈ Icc (0.131497 : ℝ) 0.131498 := by
    unfold secondMass
    constructor <;> linarith only [r_box.1, r_box.2, keep_box.1, keep_box.2, hh, hh']
  have hv : 2 - star.q - secondMass star.p ∈ Icc (1.74176 : ℝ) 1.74177 := by
    constructor <;> linarith only [q_box.1, q_box.2, hc.1, hc.2]
  unfold scale
  constructor
  · linarith only [slope_box.2, mul_le_mul hc.1 hv.1 (by norm_num)
      (show 0 ≤ secondMass star.p by linarith only [hc.1])]
  have hp : 0 ≤ 2 - star.q - secondMass star.p := by linarith only [hv.1]
  linarith only [slope_box.1, mul_le_mul hc.2 hv.2 hp (by norm_num)]

end Rati.Condensation.NoisyParity.Masks.Frozen
