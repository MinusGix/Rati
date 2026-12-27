/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveThird

/-!
# Paying for a split before the last mark
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Dialogue TwoReader

/-- Twice the charge forced by two nested silent rectangles. The
outer rectangle has excluded widths u and v, the inner one x and y.
The first term knows the final mark, the second pays for separating
the two stages, the last pays for seeing the early mark before exit. -/
def layer (n : Noise) (x y u v : ℝ) :=
  2 * Priority.left n.p x y + (1-x)*2*log 2*min v (y-v) + (x-u)*(v/y)*peakH n y

variable {n : Noise} {q r x y b c v : ℝ}

theorem layer_base (n : Noise) (x y : ℝ) (h : 0 ≤ y) :
    layer n x y x 0 = 2 * Priority.left n.p x y := by
  simp [layer,min_eq_left h]

theorem left_delta (n : Noise) (x y : ℝ) :
    2 * Priority.left n.p x y = 2 * side n.p y - x * peakH n y := by
  unfold peakH side Priority.left
  ring

namespace Target

variable (p : Target n q r)
include p

theorem late (l : r ≤ y) (u : y ≤ 1) : Dialogue.value n ≤ Priority.left n.p q y := by
  rcases u.eq_or_lt with e|h
  · exact e.symm ▸ p.full
  rcases l.eq_or_lt with e|g
  · exact e ▸ p.second.ge
  have m := left_between n (show q ≤ 1 by linarith only [p.ordered,p.small])
    (p.pos.trans p.ordered).le g h
  exact (le_min p.second.ge p.full).trans m.le

theorem close (a : 0 ≤ x) (u : y ≤ 1 / 3) (cheap : Priority.left n.p x y ≤ Dialogue.value n) :
    y ≤ q + x := by
  rcases le_or_gt y q with h|h
  · exact h.trans (le_add_of_nonneg_right a)
  have b := side_slope n p.pos.le h.le u
  have k : peakH n y ≤ log 2 := binEntropy_le_log_two
  exact le_of_mul_le_mul_left (show log 2 * y ≤ log 2 * (q+x) by
    linarith only [b,cheap,p.first,left_delta n x y,mul_le_mul_of_nonneg_left k a])
    (log_pos (by norm_num))

/-- The only way to reach or pass the short reply rate is to do
it in a single message, after the other sender has reached q. -/
theorem jump_only (a : 0 ≤ b) (k : b < r) (u : x ≤ 1) (v : y ≤ 1 / 3)
    (s : b + y ≤ q + r) (old : Priority.left n.p b y ≤ Dialogue.value n)
    (new : layer n y x y b ≤ 2 * Dialogue.value n) (l : r ≤ x) : b = 0 ∧ y = q := by
  have m := p.close a v old
  have d : y-q ≤ min b (x-b) := le_min (by linarith only [m]) (by linarith only [s,l])
  have pos := (p.pos.trans p.ordered).trans_le l
  have h : 0 < peakH n x := binEntropy_pos
    (mul_pos (by linarith only [n.small]) pos)
    ((mul_lt_of_lt_one_left pos (sub_lt_self _ n.pos)).trans_le u)
  have g : peakH n x < (1-y)*2*log 2 := by
    apply binEntropy_le_log_two.trans_lt
    exact lt_mul_of_one_lt_left (log_pos (by norm_num)) (by linarith only [v])
  simp only [layer,sub_self,zero_mul,add_zero] at new
  have c := p.late l u
  have eq : b = 0 := by
    by_contra! nonzero
    have w := lt_min (lt_of_le_of_ne a (Ne.symm nonzero))
      (sub_pos.mpr (k.trans_le l))
    have i := (mul_le_mul_of_nonneg_right d h.le).trans_lt (mul_lt_mul_of_pos_left g w)
    linarith only [i,c,left_delta n q x,left_delta n y x,new]
  rw [eq,min_eq_left (by linarith only [pos]),mul_zero] at new
  refine ⟨eq,le_antisymm (by linarith only [m,eq]) ?_⟩
  exact le_of_mul_le_mul_right (show q*peakH n x ≤ y*peakH n x by
    linarith only [c,left_delta n q x,left_delta n y x,new]) h

/-- If either width exceeds q, the other must be small enough that
the entropy of splitting the former can cover the cost of waiting. -/
theorem split_pays (a : q ≤ x) (i : x ≤ 1 / 3) (j : y ≤ 1 / 3) (t : 0 ≤ y)
    (cheap : Priority.left n.p x y ≤ Dialogue.value n) :
    y * peakH n x ≤ (1-y) * 2 * log 2 * x := by
  have m := p.close (p.pos.le.trans a) j cheap
  have h : 0 ≤ x := p.pos.le.trans a
  have e : 0.92 ≤ (1-y)*2*log 2 := by
    linarith only [mul_le_mul_of_nonneg_left log_floor
      (show 0 ≤ (1-y)*2 by linarith only [j]),j]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e h)
  rcases peakH_small n ⟨h,i⟩ with z|z
  · linarith only [mul_le_mul_of_nonneg_left z t,m,a]
  linarith only [mul_le_mul j z (peakH_bounds n ⟨h,i⟩).1 (by norm_num)]

theorem need (a : q ≤ x) (d : q ≤ y) (i : x ≤ 1 / 3) (j : y ≤ 1 / 3) (s : q + r ≤ x + y) :
    2 * (Dialogue.value n - Priority.left n.p x y) ≤
      2 * (side n.p x - Dialogue.value n) + (x-q) * peakH n y := by
  have u : Dialogue.value n - Priority.left n.p q y ≤ side n.p x - Dialogue.value n := by
    rcases le_total r y with h|h
    · have m := (Diagonal.side_rises n).monotoneOn
        ⟨p.pos.le,by linarith⟩ ⟨p.pos.le.trans a,by linarith⟩ a
      linarith only [m,p.first,p.late h (by linarith only [j])]
    have k := side_sum n p.pos p.ordered p.small a d i j s
    have l : peakH n y ≤ peakH n r := by
      have b : 0 ≤ 1-n.p := by linarith only [n.small]
      have z := mul_nonneg b (p.pos.le.trans d)
      have m := mul_le_mul_of_nonneg_left h b
      have w : (1-n.p)*r ≤ 2⁻¹ := (mul_le_of_le_one_left (p.pos.le.trans p.ordered.le)
        (sub_le_self _ n.pos.le)).trans (by linarith only [p.small])
      exact binEntropy_strictMonoOn.monotoneOn ⟨z,m.trans w⟩ ⟨z.trans m,w⟩ m
    linarith only [k,p.first,p.second,left_delta n q y,left_delta n q r,
      mul_le_mul_of_nonneg_left l p.pos.le]
  linarith only [u,left_delta n x y,left_delta n q y]

end Target

end Rati.Condensation.NoisyParity.Masks.Interactive
