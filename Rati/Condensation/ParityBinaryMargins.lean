/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryVote
import Rati.Condensation.ParityBinaryDrift
import Rati.Learning.BinaryEntropy

/-!
# Prediction margins at the common binary optimum

Binary entropy bounds the mass of either mark by the square of
the correlation. This still controls the sign of each prediction
margin arbitrarily close to independence.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Priority.Diagonal Risk Rati.Learning

open Weak

/-- Error when either mark is treated as evidence for the marked bit. -/
def baseError (p q : ℝ) := (1 - 2 * (1 - p) * q + (1 - p) * q ^ 2) / 2

/-- Mass of a single disagreement on the rare mask face. -/
def bonus (p q : ℝ) := p * q ^ 2 / 2

theorem base_eq (p q : ℝ) (j : Bool) :
    rate p q q j = baseError p q := by
  cases j <;> simp [rate,firstGain,secondGain,baseError] <;> ring

theorem bonus_pos (n : Noise) : 0 < bonus n.p (bias n) :=
  half_pos (mul_pos n.pos (pow_pos (bias_mem n).1 _))

theorem bias_lt_square (n : Noise) : bias n < corr n ^ 2 := by
  have p := (bias_mem n).1
  have k : bias n ≤ 1 / 4 := Priority.first_cap n (mem n)
  have a := mul_pos n.pos p
  have b := mul_pos (show 0 < 1 - n.p by linarith [n.small]) p
  have x := binary_chord a.le (by linarith only [k,b])
  have y := binary_chord b.le (by linarith only [k,a])
  have h := value_lt_info n
  rw [← side_bias,side] at h
  have g := variance_le_binary_entropy n.pos.le (by linarith [n.small])
  apply lt_of_mul_lt_mul_right _ (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  unfold corr
  linarith only [x,y,h,g]

variable {n : Noise} (high : crossing.p ≤ n.p)
include high

theorem half_margin : 2 * ((1 - n.p) * bias n) < corr n / 2 := by
  have a := (Anchor.ceiling high).trans Anchor.range.2
  have b : bias n < 0.36 * corr n := by
    rcases le_total (corr n) 0.36 with h|h
    · linarith only [bias_lt_square n,mul_le_mul_of_nonneg_right h (corr_pos n).le]
    linarith only [h,a]
  have d := mul_le_mul_of_nonneg_right a (corr_pos n).le
  have e : 2 * ((1 - n.p) * bias n) = bias n + corr n * bias n := by unfold corr; ring
  linarith only [d,b,e,corr_pos n]

/-- Even the better of the two optimized forecasts is strictly
closer to blind guessing than to copying the other parity. -/
theorem worse_than_midpoint :
    (n.p + 1 / 2) / 2 < baseError n.p (bias n) - bonus n.p (bias n) := by
  have c := half_margin high
  have d := mul_pos (corr_pos n) (sq_pos_of_pos (bias_mem n).1)
  unfold corr at c d
  unfold baseError bonus
  linarith only [c,d]

theorem margins (m : Mode) (j : Bool) :
    signedMass n.p (bias n) m j ≤ firstGain n.p (bias n) j ∧
      0 ≤ secondGain n.p (bias n) (bias n) j := by
  have a := half_margin high
  have p := (bias_mem n).1
  have v := mul_pos n.pos p
  have c := corr_pos n
  unfold corr at a c
  have k := mul_lt_mul_of_pos_right a p
  have d := mul_pos c p
  have w := mul_pos v p
  constructor
  · cases m <;> cases j <;> simp only [signedMass,firstGain,Bool.false_eq_true,ite_true,
      ite_false] <;> linarith only [k,d,w,v,p,mul_pos d p]
  cases j <;> simp only [secondGain,Bool.false_eq_true,ite_true,ite_false] <;>
    linarith only [k,d,v]

end Rati.Condensation.NoisyParity.Masks.Binary
