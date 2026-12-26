/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryRadius
import Rati.Condensation.ParityBinaryShape
import Rati.Condensation.ParityEqualMarks

/-!
# A mark independent of the bit cannot be too wide

A double mark leaves the bit exactly fair. It costs the whole binary
entropy on every unmarked row, up to the price of erasures.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

variable {T} {u x y : ℝ}

private theorem flat_gap (h : High n) (hu : u ∈ Ioc (0 : ℝ) (1 / 58))
    (tie : Priority.joint n.p (2 * u) (2 * u) = side n.p (2 * u))
    (hy : y ∈ Ioc (0 : ℝ) 0.05) (le : u ≤ y) :
    side n.p (2 * u) + 0.9 * (y - u) * sideSlope n y ≤ (1 - y) * binEntropy y := by
  have ur : 2 * u ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hu.1,hu.2]
  have gy := side_gain n (show 2 * y ∈ Icc (0 : ℝ) 1 by
    constructor <;> linarith [hy.1,hy.2])
  rw [mul_div_cancel_left₀ _ two_ne_zero] at gy
  have up : side n.p (2 * u) ≤ (1 - u) * information n := by
    linarith only [joint_gain n ur ur,tie,
      mul_nonneg (mul_nonneg (info_pos n).le hu.1.le) (sub_nonneg.mpr ur.2)]
  have p := middle_window.prices h hy
  have d : 1 ≤ sideSlope n y := by
    have b := p.2.2
    unfold lossFactor at b
    linarith only [b,log_small hy.1 (by linarith only [hy.2])]
  have b : 0.9 * sideSlope n y ≤ (1 - y) * sideSlope n y - y * information n := by
    linarith only [d,hy.2,mul_le_mul_of_nonneg_right hy.2 (zero_le_one.trans d),
      mul_le_mul_of_nonneg_left h.cap hy.1.le]
  have g := side_secant n hu.1 le (by linarith only [hy.2])
  linarith only [mul_le_mul_of_nonneg_left (add_le_add g gy)
      (show 0 ≤ 1 - y by linarith only [hy.2]),mul_le_mul_of_nonneg_left up hy.1.le,
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr le)]

theorem Contender.flat (a : T.Contender u) (order : T.size ≤ T.swap.size)
    (f : T.Flat (1 / 2) true) : T.swap.size ≤ u := by
  by_contra! excess
  have hy : T.swap.size ∈ Ioc (0 : ℝ) 0.05 :=
    ⟨a.center.1.trans excess,by linarith only [a.small,T.size_nn]⟩
  have k := T.flag_cost a.cap a.high hy.1
  have e (i : I) : T.chance i = T.swap.size := f rfl i
  have b : T.averageFlag = binEntropy T.swap.size := by
    simp only [averageFlag,e,ProbDist.expect_const]
  have c : T.markedFlag = T.size * binEntropy T.swap.size := by
    simp only [markedFlag,e,ProbDist.expect_mul_const]
    rfl
  rw [b,c] at k
  obtain ⟨p,_,l⟩ := middle_window.prices a.high hy
  have g : 0.9 * (T.swap.size - u) ≤ 1.6 * T.loss := by
    apply le_of_mul_le_mul_right _ p
    linarith only [k,a.left,T.markedCost_nn,flat_gap a.high a.center a.tie hy excess.le,
      mul_le_mul_of_nonneg_right l T.loss_nn,mul_le_mul_of_nonneg_right order
        (binEntropy_nonneg hy.1.le (by linarith only [hy.2]))]
  linarith only [g,excess,a.credit order excess.le,T.room_nn]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
