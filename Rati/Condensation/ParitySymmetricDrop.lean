/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySymmetricSecant
import Rati.Condensation.ParitySymmetricMotion

/-!
# The absolute cost of equal information on the small-mark branch
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set

variable {n m : Noise} {x y : ℝ}

/-- A coarse rational multiple of a bit suffices for the slope.
The only numerical input here is 2^5 ≤ (7/2)^3. -/
private theorem slope (hx : 0 < x) (xy : x ≤ y) (hy : y ≤ 2 / 9) :
    5 / 3 * log 2 * (y - x) ≤ binEntropy y - binEntropy x := by
  have u := hx.trans_le xy
  have v : 0 < 1 - y := by linarith only [hy]
  have z : 0 < 1 - x := by linarith only [hy,xy]
  have p := log_le_log (by norm_num : (0:ℝ) < 2^5)
    (show (2:ℝ)^5 ≤ (7/2)^3 by norm_num)
  rw [log_pow,log_pow] at p
  norm_num at p
  have l := log_le_log (by norm_num) (show (7 : ℝ) / 2 ≤ (1 - y) / y by
    rw [le_div_iff₀ u]
    linarith only [hy])
  rw [log_div v.ne' u.ne'] at l
  have a := Rati.Learning.sub_le_mul_log_div hx.le u.le (fun _ => u.ne')
  have b := Rati.Learning.sub_le_mul_log_div z.le v.le (fun _ => v.ne')
  rw [log_div hx.ne' u.ne'] at a
  rw [log_div z.ne' v.ne'] at b
  have k : 5/3 * log 2 ≤ log (1-y) - log y := by linarith only [l,p]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
  linarith only [a,b,mul_le_mul_of_nonneg_right k (sub_nonneg.mpr xy)]

theorem side_change (n : Noise) (hx : 0 < x) (xy : x ≤ y) (hy : y ≤ 2 / 9) :
    5 / 6 * log 2 * (y-x) ≤ side n.p y - side n.p x := by
  have h (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :=
    slope (mul_pos ha.1 hx) (mul_le_mul_of_nonneg_left xy ha.1.le)
      ((mul_le_of_le_one_left (hx.le.trans xy) ha.2.le).trans hy)
  rw [side,side]
  linarith only [h n.p ⟨n.pos,by linarith only [n.small]⟩,
    h (1-n.p) ⟨by linarith only [n.small],by linarith only [n.pos]⟩]

/-- Above the point with width 2/9 the unnormalized cost itself
decreases. Weighting the singleton and joint comparisons by 12 and 5
cancels the unknown change of width. -/
theorem balanced_drop (cap : balanced n ≤ 2 / 9) (up : n.p < m.p) :
    balancedCost m ≤ balancedCost n - (binEntropy m.p - binEntropy n.p) / 153 := by
  have move := balanced_strict n up
  have s := side_change m (balanced_mem m).1 move.le cap
  have j := joint_change m (balanced_mem m).1 move (balanced_lt_one n)
  rw [balanced_joint] at j
  have t := (carry_trial up.le (balanced_half n) (balanced_half n)).2.2.1
  have k := joint_noise_drop up.le (balanced_half n) (balanced_half n)
  rw [balanced_joint n] at k
  have a := binEntropy_strictMonoOn ⟨n.pos.le,by linarith only [n.small]⟩
    ⟨m.pos.le,by linarith only [m.small]⟩ up
  unfold balancedCost
  linarith only [s,j,t,k,mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr a.le)]

theorem balanced_falls (cap : balanced n ≤ 2 / 9) (up : n.p < m.p) :
    balancedCost m < balancedCost n := by
  have a := binEntropy_strictMonoOn ⟨n.pos.le,by linarith only [n.small]⟩
    ⟨m.pos.le,by linarith only [m.small]⟩ up
  exact (balanced_drop cap up).trans_lt (sub_lt_self _ (by linarith only [a]))

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
