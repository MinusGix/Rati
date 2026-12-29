/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAuditBalance

/-!
# Column bounds for an approximate readout

The simulator uses the same mean on both disagreements. One clipped
agreement row is controlled from above, the other from below. The
extra terms in the estimates sum to zero over all output labels.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public.Audit
open Set TwoReader Masks Rati.Learning
open Channel Rati.Math

def shifted (h : ℝ) (f : State → ℝ) :=
  (1 - 2 * h) * center f + h * (f (false, true) + f (true, false))

variable {n : Noise} {h c t : ℝ} {f : State → ℝ} (a : Balance (ratio n) h c)
  (l : Fits n f t)

include a in
theorem Balance.twice : 2 * h ≤ c := by
  linarith only [a.left, mul_nonneg (sub_nonneg.mpr (ratio_mem n).2.le) a.nonneg]

include a l

theorem shift_le : shifted h f - center f ≤ 2 * h * t := by
  unfold shifted
  have e := l.high false
  have d := l.high true
  simp only [Bool.not_false, Bool.not_true] at e d
  linarith only [mul_le_mul_of_nonneg_left e a.nonneg, mul_le_mul_of_nonneg_left d a.nonneg]

theorem off_error (b : Bool) :
    max (f (b, !b) - shifted h f) 0 ≤ c * t + h * (center f - f (!b, b)) := by
  have k : h ≤ c := by linarith only [a.twice, a.nonneg]
  have m := mul_le_mul_of_nonneg_left (l.high b) (a.nonneg.trans k)
  have z := mul_le_mul_of_nonneg_left (l.high (!b)) a.nonneg
  rw [Bool.not_not] at z
  refine max_le ?_ (by linarith only [z, mul_le_mul_of_nonneg_right k l.nonneg])
  rw [← a.level] at m ⊢
  cases b <;> simp only [shifted, Bool.not_false, Bool.not_true] at * <;> linarith only [m]

variable {s : ℝ}

theorem top_error (b : Bool)
    (u : s ≤ max (f (b, b) + shifted h f - center f) (ratio n * shifted h f)) :
    max (s - f (b, b)) 0 ≤ c * t := by
  have m := mul_le_mul_of_nonneg_right a.twice l.nonneg
  have v := shift_le a l
  apply max_le _ (mul_nonneg (le_trans (by linarith only [a.nonneg]) a.twice) l.nonneg)
  rw [sub_le_iff_le_add]
  refine u.trans (max_le (by linarith only [v, m]) ?_)
  linarith only [mul_le_mul_of_nonneg_left v (ratio_mem n).1.le,
    mul_le_mul_of_nonneg_right a.right l.nonneg, l.low b]

theorem bottom_error (b : Bool)
    (u : s ≤ max (f (b, b) + shifted h f - center f) (ratio n * shifted h f)) :
    max (f (!b, !b) - (2 * shifted h f - s)) 0 ≤
      c * t + (2 - ratio n) * (center f - shifted h f) := by
  have p := (ratio_mem n).2
  have v := shift_le a l
  have z : 0 ≤ c * t + (2 - ratio n) * (center f - shifted h f) := by
    linarith only [mul_le_mul_of_nonneg_right a.left l.nonneg,
      mul_le_mul_of_nonneg_left v (by linarith only [p] : 0 ≤ 2 - ratio n)]
  apply max_le _ z
  have d : f (b, b) + f (!b, !b) = 2 * center f := by
    cases b <;> simp [center] <;> ring
  rcases le_max_iff.mp u with u | u
  · rcases le_total (center f) (shifted h f) with e | e
    · linarith only [u, d, e, z]
    have y := mul_nonneg (sub_nonneg.mpr p.le) (sub_nonneg.mpr e)
    linarith only [u, d, y, mul_nonneg (a.nonneg.trans
      (show h ≤ c by linarith only [a.nonneg, a.twice])) l.nonneg]
  have g : ratio n ≤ c := by
    linarith only [a.right, mul_nonneg (ratio_mem n).1.le a.nonneg]
  linarith only [u, d, l.low b, mul_le_mul_of_nonneg_right g l.nonneg]

end Rati.Condensation.NoisyParity.Words.Public.Audit
