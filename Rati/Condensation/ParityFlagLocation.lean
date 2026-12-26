/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityHighNoise
import Rati.Condensation.ParityFlagScale

/-!
# Locate both majority flags

Compare a cheap table with the explicit equal-mark rule. The singletons
cap the larger majority flag, while the joint cost forces the sum of
the two flag sizes. Both sizes lie in the interval used for prices.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

/-- Matching priority forces both flag sizes close to the same scale. -/
theorem locate (h : VeryHigh n) (m : E.mass ≤ 2 * information n)
    (a : E.singleton ≤ information n) (b : E.swap.singleton ≤ information n)
    (c : contribution E.retained ≤ Priority.pinScore n) :
    Close n E.size ∧ Close n E.swap.size := by
  have i := info_pos n
  have p := (scale_mem n).1
  have t := E.width_nonneg
  have g := pin_gain n (h.small.trans (by norm_num))
  have cheap : contribution E.retained ≤ information n := by
    have f : 0 ≤ 2 * information n * scale n * (1 - 3 * scale n) :=
      mul_nonneg (by positivity) (by linarith only [h.small])
    linarith only [c,g,f]
  have s := E.stability h.weak m a b cheap
  have e : E.error ≤ 3 * scale n ^ 2 := by
    linarith only [c,g,s,mul_le_mul_of_nonneg_right h.tiny (sq_nonneg (scale n)),
      sq_nonneg (scale n)]
  have wc := E.width_small h.weak m
  have w := E.cap_width h.weak m a b
  have wide : E.width ≤ 2*scale n := by
    linarith only [w,e,p,mul_le_mul_of_nonneg_right h.small p.le,
      mul_le_mul_of_nonneg_right wc t,
      mul_le_mul_of_nonneg_right h.tiny t,t]
  have mid : E.width ≤ 101/100 * scale n := by
    linarith only [w,e,p,pow_le_pow_left₀ t wide 2,mul_le_mul_of_nonneg_right h.small p.le]
  have sq := pow_le_pow_left₀ t mid 2
  have top : E.width ≤ scale n + 33 * scale n^2 := by
    linarith only [w,sq,e,sq_nonneg (scale n)]
  have total : 2 * scale n - 39 * scale n^2 ≤ E.size + E.swap.size := by
    apply le_of_mul_le_mul_left _ i
    linarith only [g,c,E.gain_bound h.weak m,E.error_nonneg,
      mul_le_mul_of_nonneg_left sq i.le,mul_nonneg i.le (sq_nonneg (scale n))]
  have r := E.size_le_width
  have l : E.swap.size ≤ E.width := le_max_right _ _
  have cap := mul_le_mul_of_nonneg_right h.scale_corr p.le
  unfold Close
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [total,top,r,l,cap,sq_nonneg (scale n)]

theorem locate_table {S : Type} [Finite S] (n : Noise) (x : Axis I) (y : Axis J)
    (s : I × J → S) (h : VeryHigh n) (cheap : Axis.cost n x y s ≤ Priority.pinScore n) :
    ∃ z, let D := away n x y s z
         D.mass ≤ 2 * information n ∧ Close n D.size ∧ Close n D.swap.size := by
  have i := info_pos n
  have p := (scale_mem n).1
  have g := pin_gain n (h.small.trans (by norm_num))
  have strict : Axis.cost n x y s < information n := by
    have f : 0 < 2 * information n * scale n * (1 - 3 * scale n) :=
      mul_pos (by positivity) (by linarith only [h.small])
    linarith only [cheap,g,f]
  obtain ⟨z,m⟩ := frequent n x y s h.weak strict
  rw [Axis.cost,max_lt_iff,max_lt_iff] at strict
  exact ⟨z,m,(away n x y s z).locate h m
    ((singleton_le n x y s z).trans strict.1.1.le)
    ((swap_singleton_le n x y s z).trans strict.1.2.le) ((joint_le n x y s z).trans cheap)⟩

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
