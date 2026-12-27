/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelRevealCosts

/-!
# Lower bounds on the information left by heavy atoms
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable (n : Noise) {u v a b c d : ℝ}

theorem scale_rect (p a b c d t : ℝ) :
    rect p (t*a) (t*b) c d = t * rect p a b c d := by
  have shift (k x y : ℝ) : k * mix p (t*x) (t*y) = t * (k * mix p x y) := by
    unfold mix
    ring
  rw [rect,rect,shift,shift,scale_pair]
  ring

theorem rect_equal (p u v : ℝ) :
    rect p u u v v = u*v*(log 2 - binEntropy p) := by
  calc
    _ = u * rect p 1 1 v v := by simpa only [mul_one] using scale_rect p 1 1 v v u
    _ = _ := by
      rw [rect_swap _ 1 1]
      have e := scale_rect p 1 1 1 1 v
      rw [mul_one,rect_all] at e
      rw [e,mul_assoc]

theorem rect_floor (ha : u ≤ a) (hb : u ≤ b) (hc : v ≤ c) (hd : v ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*v*(log 2 - binEntropy n.p) ≤ rect n.p a b c d := by
  rw [← rect_equal]
  have h := rect_homogeneous n hv hv (a := u) (b := u) (x := a) (y := b)
    hu hu zero_le_one
    (by rw [one_mul]; exact ha) (by rw [one_mul]; exact hb)
  simp only [one_mul] at h
  rw [rect_swap n.p a b] at h
  rw [rect_swap n.p a b]
  refine h.trans ?_
  simpa only [one_mul] using rect_homogeneous n (hu.trans ha) (hu.trans hb) hv hv zero_le_one
    (x := c) (y := d) (by rwa [one_mul]) (by rwa [one_mul])

theorem rect_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < rect n.p a b c d := by
  have u := lt_min ha hb
  have v := lt_min hc hd
  have p : 0 < log 2 - binEntropy n.p :=
    sub_pos.mpr (binEntropy_lt_log_two.mpr (by linarith [n.small]))
  exact (mul_pos (mul_pos u v) p).trans_le
    (rect_floor n (min_le_left _ _) (min_le_right _ _)
      (min_le_left _ _) (min_le_right _ _) u.le v.le)

theorem rect_symm (p x y : ℝ) : rect p x y 1 1 = rect p y x 1 1 := by
  rw [rect_flip p y x,rect_swap,rect_flip (1-p) 1 1,sub_sub_cancel,rect_swap]

/-- With positive masses on both slices a strict increase of either
one strictly increases the residual against an unobserved bit. -/
theorem rect_strict (hu : 0 < u) (ha : u < a) (hb : u ≤ b) :
    u * (log 2 - binEntropy n.p) < rect n.p a b 1 1 := by
  have e (z : ℝ) : rect n.p u z 1 1 = u * joint n.p (1-z/u) 0 := by
    have k := scale_rect n.p 1 (z/u) 1 1 u
    rw [mul_one,mul_div_cancel₀ _ hu.ne'] at k
    rw [k,← rect_joint,sub_sub_cancel,sub_zero]
  have low : 1 - a/u < 0 := sub_neg.mpr ((one_lt_div hu).mpr ha)
  have strict := joint_strict_left n (r := 0) zero_lt_one (low.le.trans zero_le_one)
    (show (0 : ℝ) ≤ 1 from zero_le_one) low
  have f := rect_joint n.p 0 0
  rw [sub_zero,rect_all] at f
  have sm := rect_homogeneous n zero_le_one zero_le_one (a := a) (b := u)
    (hu.trans ha).le hu.le zero_le_one (x := a) (y := b) (by simp) (by simpa)
  simp only [one_mul] at sm
  rw [rect_symm _ a u,e] at sm
  exact (mul_lt_mul_of_pos_left (f.trans_lt strict) hu).trans_le sm

theorem rect_rigid (hu : 0 < u) (ha : u ≤ a) (hb : u ≤ b)
    (le : rect n.p a b 1 1 ≤ u * (log 2 - binEntropy n.p)) : a = u ∧ b = u := by
  exact ⟨(ha.eq_or_lt.resolve_right fun k => (rect_strict n hu k hb).not_ge le).symm,
    (hb.eq_or_lt.resolve_right fun k =>
      (rect_strict n hu k ha).not_ge ((rect_symm _ _ _).trans_le le)).symm⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
