/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.SharedCoins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two settings linked by a noisy bit

The two coordinates index the two settings. We use sums over both
settings, so a probability averaged over a fair setting is half a sum.
-/

@[expose] public section

namespace Rati.Physics.Stream.Triple.Drift

/-- Average from the perspective of a writer whose setting flips with chance d. -/
def blend (d x y : ℚ) := (1 - d) * x + d * y

def UnitDiff (x : ℚ) : Prop := -1 ≤ x ∧ x ≤ 1

variable {d a b u v w t : ℚ}

private theorem neg_diff (h : UnitDiff a) : UnitDiff (-a) := by
  unfold UnitDiff at *
  constructor <;> linarith

private theorem pos_blend (l : 0 ≤ d) (h : d ≤ 1 / 2) (x : 0 < u) (y : 0 < v) :
    0 < blend d u v :=
  add_pos_of_pos_of_nonneg (mul_pos (by linarith) x) (mul_nonneg l y.le)

/-- If the first setting contributes no positive separation, the second
must do so much work that both raw slopes are positive (orient b upwards).
Both decoder columns are then forced to have the same orientation. -/
private theorem forced (l : 0 ≤ d) (h : d ≤ 1 / 2)
    (hb : UnitDiff b) (hu : UnitDiff u) (hv : UnitDiff v)
    (hw : UnitDiff w) (ht : UnitDiff t) (pos : 0 ≤ b)
    (bad : a * blend d u v ≤ 0)
    (f : 1 - d < a * blend d u v + b * blend d v u)
    (g : 1 - d < a * blend d w t + b * blend d t w) :
    0 < blend d u v ∧ 0 < blend d w t := by
  have hd : 0 ≤ 1 - d := by linarith
  have big : 1 - d < blend d v u := by
    by_contra! small
    linarith only [bad, f, mul_le_mul_of_nonneg_left small pos,
      mul_le_mul_of_nonneg_right hb.2 hd]
  unfold blend at big
  have up : 0 < u := by
    by_contra! no
    linarith only [big, mul_nonpos_of_nonneg_of_nonpos l no,
      mul_le_mul_of_nonneg_left hv.2 hd]
  have vp : 0 < v := by
    by_contra! no
    linarith only [big, mul_nonpos_of_nonneg_of_nonpos hd no,
      mul_le_mul_of_nonneg_left hu.2 l, h]
  have first := pos_blend l h up vp
  have ha : a ≤ 0 := le_of_not_gt fun p => (mul_pos p first).not_ge bad
  have ab : blend d a b ≤ 1 - d := by
    unfold blend
    linarith only [mul_nonpos_of_nonneg_of_nonpos hd ha, mul_le_mul_of_nonneg_left hb.2 l, h]
  have ba : blend d b a ≤ 1 - d := by
    unfold blend
    linarith only [mul_nonpos_of_nonneg_of_nonpos l ha, mul_le_mul_of_nonneg_left hb.2 hd]
  have flip (x y : ℚ) : a * blend d x y + b * blend d y x =
      blend d a b * x + blend d b a * y := by unfold blend; ring
  rw [flip] at f g
  have ap : 0 < blend d a b := by
    by_contra! no
    linarith only [f, mul_nonpos_of_nonpos_of_nonneg no up.le,
      mul_le_mul_of_nonneg_right ba vp.le, mul_le_mul_of_nonneg_left hv.2 hd]
  have bp : 0 < blend d b a := by
    by_contra! no
    linarith only [f, mul_nonpos_of_nonpos_of_nonneg no vp.le,
      mul_le_mul_of_nonneg_right ab up.le, mul_le_mul_of_nonneg_left hu.2 hd]
  refine ⟨first, pos_blend l h ?_ ?_⟩
  · by_contra! no
    linarith only [g, mul_nonpos_of_nonneg_of_nonpos ap.le no,
      mul_le_mul_of_nonneg_left ht.2 bp.le, ba]
  · by_contra! no
    linarith only [g, mul_nonpos_of_nonneg_of_nonpos bp.le no,
      mul_le_mul_of_nonneg_left hw.2 ap.le, ab]

private theorem forced_sign (l : 0 ≤ d) (h : d ≤ 1 / 2)
    (hb : UnitDiff b) (hu : UnitDiff u) (hv : UnitDiff v)
    (hw : UnitDiff w) (ht : UnitDiff t)
    (bad : a * blend d u v ≤ 0)
    (f : 1 - d < a * blend d u v + b * blend d v u)
    (g : 1 - d < a * blend d w t + b * blend d t w) :
    0 < blend d u v * blend d w t := by
  rcases le_total 0 b with pos | neg
  · obtain ⟨p, q⟩ := forced l h hb hu hv hw ht pos bad f g
    exact mul_pos p q
  · have flip (x y : ℚ) : blend d (-x) (-y) = -blend d x y := by unfold blend; ring
    obtain ⟨p, q⟩ := forced (a := -a) l h (neg_diff hb) (neg_diff hu) (neg_diff hv)
      (neg_diff hw) (neg_diff ht) (neg_nonneg.mpr neg)
      (by simpa only [flip, neg_mul_neg] using bad)
      (by simpa only [flip, neg_mul_neg] using f)
      (by simpa only [flip, neg_mul_neg] using g)
    simpa only [flip, neg_mul_neg] using mul_pos p q

/-- When both last reports strongly separate 11 from 00, their response
probabilities must increase in the same direction at each write setting. -/
theorem aligned (l : 0 ≤ d) (h : d ≤ 1 / 2)
    (hb : UnitDiff b) (hu : UnitDiff u) (hv : UnitDiff v)
    (hw : UnitDiff w) (ht : UnitDiff t)
    (f : 1 - d < a * blend d u v + b * blend d v u)
    (g : 1 - d < a * blend d w t + b * blend d t w) :
    0 < blend d u v * blend d w t := by
  by_cases p : a * blend d u v ≤ 0
  · exact forced_sign l h hb hu hv hw ht p f g
  by_cases q : a * blend d w t ≤ 0
  · rw [mul_comm]
    exact forced_sign l h hb hw ht hu hv q g f
  have both := mul_pos (lt_of_not_ge p) (lt_of_not_ge q)
  by_contra! bad
  have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) bad
  linarith only [both, this]

/-- If the two settings prefer opposite stored bits, the necessary separation
forces a low raw response to the less preferred bit. -/
private theorem opposite {x y : ℚ} (l : 0 ≤ d) (h : d ≤ 1 / 2)
    (hy : 0 ≤ y) (hv : v ≤ 1)
    (sep : 1 - d < blend d x y - blend d u v + (blend d v u - blend d y x)) :
    d ≤ (1 - d) * (x - u) := by
  have hd : 0 ≤ 1 - 2 * d := by linarith
  unfold blend at sep
  have e : d < (1 - 2 * d) * (x - u) := by
    linarith only [sep, mul_nonneg hd hy,
      mul_le_mul_of_nonneg_left hv hd]
  have pos : 0 ≤ x - u := by
    by_contra! no
    linarith only [e, l, mul_nonpos_of_nonneg_of_nonpos hd no.le]
  linarith only [e, mul_nonneg l pos]

/-- A large average response guarantees a large peak even in the worse
setting. The separation premise rules out hiding all errors in one mode. -/
theorem peak {x y E : ℚ} (l : 0 ≤ d) (h : d ≤ 1 / 2)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hv : v ≤ 1)
    (high : 2 - E ≤ blend d x y + max (blend d y x) (blend d v u))
    (sep : 1 - d < (blend d x y - blend d u v) +
      (max (blend d y x) (blend d v u) - min (blend d y x) (blend d v u))) :
    1 - (1 - d) * E ≤ blend d x y := by
  have hd : 0 ≤ 1 - d := by linarith
  rcases le_total (blend d v u) (blend d y x) with same | diff
  · rw [max_eq_left same] at high
    unfold blend at *
    linarith only [mul_le_mul_of_nonneg_left high hd,
      mul_le_mul_of_nonneg_left hy' (show 0 ≤ 1 - 2 * d by linarith)]
  · rw [max_eq_right diff, min_eq_left diff] at sep
    rw [max_eq_right diff] at high
    have e := opposite l h hy hv sep
    unfold blend at high ⊢
    linarith only [mul_le_mul_of_nonneg_left high hd,
      mul_le_mul_of_nonneg_left e l, mul_nonneg (sq_nonneg d) hy,
      mul_nonneg (sq_nonneg (1 - d)) (sub_nonneg.mpr hv)]

end Rati.Physics.Stream.Triple.Drift
