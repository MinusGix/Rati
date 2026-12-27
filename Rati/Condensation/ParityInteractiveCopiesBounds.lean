/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesValue
import Rati.Condensation.ParityEqualMarks
import Rati.Condensation.ParityDialogueShort

/-!
# Which marks fit after a partial exchange
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {n : Noise} {q r : ℝ}

theorem below_full (n : Noise) : value n ≤ Dialogue.fullPrice n :=
  (formula n).trans_le (min_le_left _ _)

theorem below_joint (n : Noise) : value n ≤ joint n.p (rate n) (rate n) := by
  have h : rate n ≤ balanced n := min_le_right _ _
  exact ((side_rises n).monotoneOn (Ioo_subset_Icc_self (rate_mem n)) (balanced_half n) h).trans
    ((balanced_joint n).symm.trans_le
      (joint_anti n h (balanced_unit n).2 h (balanced_unit n).2))

theorem below_bit (n : Noise) : value n < binEntropy n.p :=
  (below_full n).trans_lt (Dialogue.full_below n)

theorem below_mark (n : Noise) : binEntropy (rate n / 2) < Weak.information n := by
  have k := (rate_mem n).2.trans (by norm_num : (1:ℝ)/2 < 1)
  have t := (below_joint n).trans_lt
    (joint_strict_right n k (show 0 ≤ (1:ℝ) from zero_le_one) k.le (rate_mem n).1)
  rw [OneWay.joint_eq] at t
  unfold value at t
  linarith only [t]

/-- A mark with equal rates on both bits is too expensive, even
with the best possible discount from the other reader's exits. -/
theorem uninformative (a : q ≤ rate n) (l : rate n ≤ r + r) (u : r ≤ 1 / 2) :
    value n < (1-q/2) * binEntropy r := by
  have b := rate_mem n
  have c := Weak.side_gain n (unit n)
  have t := mul_lt_mul_of_pos_right (below_mark n) (half_pos b.1)
  have h : binEntropy (rate n/2) ≤ binEntropy r :=
    binEntropy_strictMonoOn.monotoneOn ⟨(half_pos b.1).le,by linarith only [b.2]⟩
      ⟨by linarith only [b.1,l],by linarith only [u]⟩ (by linarith only [l])
  have pos := binEntropy_nonneg (show 0 ≤ r by linarith only [l,b.1]) (by linarith only [u])
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (show 1 - rate n / 2 ≤ 1 - q / 2 by linarith only [a]) pos)
  unfold value
  linarith only [c,t,mul_le_mul_of_nonneg_left h
    (show 0 ≤ 1 - rate n/2 by linarith only [b.2])]

/-- At low noise, a half mark is dearer than the full reply. Above
the switch transport this comparison from the peak. -/
theorem half (n : Noise) : value n < Priority.left n.p (rate n) (1/2) := by
  have k : switchNoise.p < 1/10 := bracket.2.trans (by norm_num [highP])
  have step {m : Noise} (l : m.p ≤ switchNoise.p) :
      value m < Priority.left m.p (rate m) (1/2) := by
    rw [early l,before l]
    exact Dialogue.above_short m (Dialogue.short_small m (l.trans k.le)).2 (by norm_num)
  rcases le_or_gt n.p switchNoise.p with l|h
  · exact step l
  have a : rate n ≤ rate switchNoise := by
    rw [after h.le,after le_rfl]
    exact (balanced_strict switchNoise h).le
  have b : (1:ℝ)/2 ∈ Icc (0:ℝ) 1 := by norm_num
  exact ((peak n).1.trans_lt (step le_rfl)).trans_le
    ((left_noise h.le (unit switchNoise) b).trans (left_anti n a b))

theorem full (a : q ≤ rate n) (k : q = rate n → switchNoise.p < n.p) :
    value n < Priority.left n.p q 1 := by
  have l : rate n ≤ Dialogue.fullRate n := min_le_left _ _
  rcases a.eq_or_lt with e|h
  · exact ((formula n).trans_le (min_le_right _ _)).trans_lt
      ((cheaper_pair (k e)).trans_le (Dialogue.full_le n (a.trans l)))
  exact (below_full n).trans_lt ((Dialogue.full_eq n).trans_lt
    (Dialogue.full_strict n (h.trans_le l)))

theorem large (a : q ≤ rate n) (k : q = rate n → switchNoise.p < n.p)
    (b : 1 / 2 ≤ r) (c : r ≤ 1) : value n < Priority.left n.p q r := by
  have f := full a k
  have m := (half n).trans_le (left_anti n a (by norm_num))
  rcases b.eq_or_lt with e|h
  · rwa [← e]
  rcases c.eq_or_lt with e|g
  · rwa [e]
  exact (lt_min m f).trans (left_between n (a.trans (unit n).2) (by norm_num) h g)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
