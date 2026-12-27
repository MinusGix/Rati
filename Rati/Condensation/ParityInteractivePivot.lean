/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveLayer

/-!
# Comparing both sides at the first halfway point
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Dialogue TwoReader

variable {n : Noise} {q r x y b c v : ℝ}

/-- If the first side has already split off half its eventual exits,
the cost of separating later exits covers their possible discount. -/
private theorem after_half (a : 0 < x) (h : x / 2 ≤ c) (k : c ≤ x) (l : 0 ≤ v)
    (p : 0 ≤ peakH n x) (w : y * peakH n x ≤ (1 - y) * 2 * log 2 * x) :
    2 * side n.p x - v * peakH n x ≤ layer n y x v c := by
  rw [layer,left_delta,min_eq_right (by linarith only [h] : x-c ≤ c)]
  have d := mul_le_mul_of_nonneg_left
    ((sub_le_self (y * peakH n x) (mul_nonneg l p)).trans w)
    (div_nonneg (sub_nonneg.mpr k) a.le)
  have e : ((x-c)/x)*((1-y)*2*log 2)*x = (x-c)*((1-y)*2*log 2) := by field_simp
  have f : (y-v) * (c/x) * peakH n x =
      y*peakH n x-v*peakH n x - ((x-c)/x)*(y*peakH n x-v*peakH n x) := by
    field_simp
    ring
  rw [f]
  linarith only [d,e]

/-- At most half of the second exits have happened. Distinguishing
early from late replies therefore costs at least this much. -/
private theorem before_half (a : 0 < y) (i : x ≤ 1 / 3) (j : y ≤ 1 / 3)
    (x0 : 0 ≤ x) (h : b ≤ x / 2) (l : 0 ≤ v) (k : v ≤ y / 2) :
    2 * Priority.left n.p x y + v * (0.644 + 0.93 * peakH n y) ≤ layer n x y b v := by
  have f := peakH_bounds n ⟨a.le,j⟩
  have e : 0.644 + 0.93 * peakH n y ≤ (1-x)*2*log 2 + 1.5*x*peakH n y := by
    linarith only [i,mul_le_mul_of_nonneg_left f.2
      (show 0 ≤ 0.93 - 1.5*x by linarith only [i]),
      mul_le_mul_of_nonneg_left log_floor (show 0 ≤ (1-x)*2 by linarith only [i])]
  have g : 1.5*x ≤ (x-b)/y := by
    rw [le_div_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_left j x0,h]
  have m := mul_le_mul_of_nonneg_left
    (e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right g f.1))) l
  rw [layer,min_eq_left (by linarith only [k] : v ≤ y-v)]
  have h' : (x-b)*(v/y)*peakH n y = v*((x-b)/y * peakH n y) := by ring
  rw [h']
  linarith only [m]

namespace Target

variable (p : Target n q r)
include p

/-- Look at the first message that brings either side to at least
half of its eventual excluded width. Here that side is the first.
The two cuts immediately before and after force the sum bound. -/
theorem pivot (lt : q < x) (d : q ≤ y) (i : x ≤ 1 / 3) (j : y ≤ 1 / 3)
    (hb : b ≤ x / 2) (hc : x / 2 ≤ c) (k : c ≤ x) (l : 0 ≤ v) (hv : v ≤ y / 2)
    (cheap : Priority.left n.p x y ≤ Dialogue.value n)
    (early : layer n x y b v ≤ 2 * Dialogue.value n)
    (late : layer n y x v c ≤ 2 * Dialogue.value n) :
    x + y < q + r := by
  have a := lt.le
  have u := p.pos.trans_le a
  have w := p.pos.trans_le d
  have h := peakH_bounds n ⟨u.le,i⟩
  have m := peakH_bounds n ⟨w.le,j⟩
  have e := (after_half u hc k l h.1 (p.split_pays a i j w.le cheap)).trans late
  have f := (before_half w i j u.le hb l hv).trans early
  have g := mul_le_mul_of_nonneg_left h.2 l
  have t : x-q ≤ 0.93*v := by
    linarith only [e,g,p.first,side_slope n p.pos.le a i,l,
      mul_le_mul_of_nonneg_right log_floor (sub_nonneg.mpr a)]
  have pos : 0 < v := by linarith only [t,lt]
  by_contra! wide
  linarith only [e,f,g,pos,p.need a d i j wide,mul_le_mul_of_nonneg_right t m.1]

theorem silent (i : x ≤ r) (j : y ≤ r) (s : x + y ≤ q + r) :
    Dialogue.value n ≤ Priority.joint n.p x y := by
  apply p.joint.trans
  have w : r ≤ 1 := by linarith only [p.small]
  have k := p.ordered.le.trans w
  rcases le_or_gt x q with a|a
  · exact joint_anti n a k j w
  rcases le_or_gt y q with b|b
  · rw [joint_swap n.p x y]
    exact joint_anti n b k i w
  exact spread n p.pos (by linarith only [p.small]) a.le b.le s

theorem silent_strict (i : x < r) (j : y < r) (s : x + y < q + r) :
    Dialogue.value n < Priority.joint n.p x y := by
  let z := min r (q+r-y)
  have h : z ≤ r := min_le_left _ _
  have m : x < z := lt_min i (by linarith only [s])
  have l : z + y ≤ q + r := le_sub_iff_add_le.mp (min_le_right _ _)
  have f : r < 1 := by linarith only [p.small]
  exact (p.silent h j.le l).trans_lt (joint_strict_left n (j.trans f)
    (i.trans f).le (h.trans f.le) m)

end Target

end Rati.Condensation.NoisyParity.Masks.Interactive
