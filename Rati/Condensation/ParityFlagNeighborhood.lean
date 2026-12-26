/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagSurplus

/-!
# A quadratic neighborhood of the first pinned flag

Both majority flags of a competitive table are within four times
the square of the first pinned probability. This is uniform over the
alphabet sizes and tends to zero faster than either probability.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

open Priority

/-- The first pinned flag is the center of a quadratic neighborhood. -/
def Near (n : Noise) (x : ℝ) := |x - pinMass n| ≤ 4 * pinMass n ^ 2

variable {n : Noise} {x : ℝ}

namespace Near
variable (a : Near n x) (h : High n)
include a h

theorem range : 0.93 * pinMass n ≤ x ∧ x ≤ 1.07 * pinMass n := by
  obtain ⟨l,u⟩ := abs_le.mp a
  constructor <;> linarith only [l,u,mul_le_mul_of_nonneg_right h.pinMass_small h.pinMass_pos.le,
    h.pinMass_pos]

theorem pos : 0 < x := by linarith only [(a.range h).1,h.pinMass_pos]

theorem small : x ≤ 0.02 := by linarith only [(a.range h).2,h.pinMass_small]

theorem unit : x ∈ Ioc (0 : ℝ) 0.02 := ⟨a.pos h,a.small h⟩

theorem mark : 2*x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [a.pos h],by linarith only [a.small h]⟩

theorem relative : 4*x ≤ corr n := by
  linarith only [(a.range h).2,h.pinMass_corr,corr_pos n,
    mul_le_mul_of_nonneg_right h.bound (corr_pos n).le]

end Near

namespace RareEvent
variable {I J : Type} [Fintype I] [Fintype J] {E : RareEvent n I J}

theorem Competitive.near (a : E.Competitive) (h : High n) : Near n E.size := by
  have p := h.pinMass_pos
  have m := h.pinMass_unit.2
  have i := info_pos n
  refine abs_le.mpr ⟨?_,by linarith only [a.above h,sq_nonneg (pinMass n)]⟩
  rcases le_or_gt (pinMass n) E.size with l | l
  · linarith only [l,sq_nonneg (pinMass n)]
  have price := erasure_price (c := 0) a.cap (by norm_num) (by norm_num)
  have j : joint n.p (2*E.swap.size) (2*E.size) <
      joint n.p (2*pinMass n) (2*pinMass n) := by
    rw [joint_swap]
    linarith only [a.budget,mul_nonneg price E.erasure_nonneg,square_gap h.pin (pinMass_eq n)]
  have f : pinMass n < E.swap.size := by
    by_contra! b
    have v : 2*pinMass n < 1 := by linarith only [m]
    have w := mul_le_mul_of_nonneg_left b zero_le_two
    have u := mul_le_mul_of_nonneg_left l.le zero_le_two
    exact j.not_ge (((joint_strict_right n v).antitoneOn (u.trans v.le) v.le u).trans
      ((joint_strict_left n (u.trans_lt v)).antitoneOn (w.trans v.le) v.le w))
  have z := joint_min_move h ⟨p.trans f,a.swap.inner h⟩ E.size_nonneg m l
  have g := joint_move n ⟨p,m.trans (by norm_num)⟩ p.le (a.swap.inner h) f.le
    (by norm_num) inner_window.gain
  rw [joint_swap _ (2*pinMass n) (2*E.swap.size)] at g
  have b : E.swap.size - pinMass n ≤ 3.5 * pinMass n ^ 2 := a.swap.above h
  apply le_of_mul_le_mul_left _ i
  linarith only [z,g,j,mul_le_mul_of_nonneg_left b i.le,mul_nonneg i.le (sq_nonneg (pinMass n))]

theorem near_table {S : Type} [Finite S] (n : Noise) (x : Axis I) (y : Axis J)
    (s : I × J → S) (h : High n) (cheap : Axis.cost n x y s ≤ pinScore n) :
    ∃ z, let D := away n x y s z
         D.mass ≤ 1 / 12 ∧ Near n D.size ∧ Near n D.swap.size := by
  have le : 2 * information n ≤ binEntropy n.p := by
    have u := h.cap
    unfold information at *
    linarith only [u,ln_two.1]
  obtain ⟨z,m⟩ := frequent_of_info n x y s le (cheap.trans_lt h.pin_lt)
  let D := away n x y s z
  have t : contribution D.retained ≤ pinScore n := (joint_le n x y s z).trans cheap
  rw [Axis.cost,max_le_iff,max_le_iff] at cheap
  have a : D.singleton ≤ pinScore n := (singleton_le n x y s z).trans cheap.1.1
  have b : D.swap.singleton ≤ pinScore n := (swap_singleton_le n x y s z).trans cheap.1.2
  have f := D.sum_cap h m (a.trans h.pin_lt.le) (b.trans h.pin_lt.le)
  have c : D.Competitive :=
    ⟨a,b,f,by linarith only [D.silence_penalty h f,t,D.stray_nonneg]⟩
  exact ⟨z,by linarith only [D.mass_single h (a.trans h.pin_lt.le),c.inner h],
    c.near h,c.swap.near h⟩

end RareEvent

end Rati.Condensation.NoisyParity.Masks.Weak
