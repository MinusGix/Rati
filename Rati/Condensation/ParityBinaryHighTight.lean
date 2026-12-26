/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryFit
import Rati.Condensation.ParityBinaryTight

/-!
# The same equality conclusion at high noise

The high-noise proof already charges the two kinds of errors
against the ideal rectangle. At the optimal widths the joint
budget makes both error probabilities zero.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

open Priority.Diagonal

theorem Contender.clean (a : T.Contender x) (l : T.size = x) (r : T.swap.size = x) :
    T.d = T.kept.d ∧ T.room = 0 := by
  let f := T.reading a.cap
  have t : 0.3 ≤ 1 / 2 + log (1 - (T.size + T.swap.size)) := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : 0 < (1:ℝ)-0.14)
    linarith only [h,log_le_log (by norm_num : 0 < (1:ℝ)-0.14) (sub_le_sub_left a.cap 1)]
  have u := f.silence_penalty a.high
    (by rw [T.size_eq a.cap,T.col_size_eq a.cap]; exact a.cap)
  rw [T.size_eq a.cap,T.col_size_eq a.cap] at u
  have v : Priority.joint n.p (2*T.size) (2*T.swap.size) = side n.p (2*x) := by
    rw [l,r,a.tie]
  have e : f.silence + T.room = T.joint := T.reading_room a.cap
  have k : 0.02*f.stray + 0.3*f.erasure + T.room ≤ 0 := by
    linarith only [u,e,v,a.budget,mul_le_mul_of_nonneg_right t f.erasure_nonneg]
  have m : f.stray = 0 := by linarith only [f.stray_nonneg,f.erasure_nonneg,k,T.room_nn]
  have y : f.erasure = 0 := by linarith only [f.stray_nonneg,f.erasure_nonneg,k,T.room_nn]
  refine ⟨?_,by linarith only [m,y,k,T.room_nn]⟩
  funext w
  have p : 0 < T.kept.P w := (Axis.table n T.x T.y).pos _
  have i := expect_zero T.kept.P
    (f := fun u => f.d u * (1 - T.kept.union u)) (fun u =>
      mul_nonneg (f.d_mem u).1 (sub_nonneg.mpr (T.kept.ideal.d_mem u).2)) m p
  have j := expect_zero T.kept.P
    (f := fun u => (1 - f.d u) * T.kept.union u) (fun u =>
      mul_nonneg (sub_nonneg.mpr (f.d_mem u).2) (T.kept.ideal.d_mem u).1) y p
  have g : T.kept.union w = T.kept.d w := by
    rw [RareEvent.union,T.tag_eq a.cap,T.col_eq a.cap]
    rfl
  change f.d w = _
  linarith only [i,j,g]

theorem Contender.tight {μ : Law Bool} {T : Channel n (Bool × Bool) (Bool × Bool) S}
    (a : T.Contender (bias n / 2)) (l : T.x = Axis.ofMask μ) (r : T.y = Axis.ofMask μ) :
    (∃ b, μ.p b = bias n) ∧ ∃ i j, T.Tight (bias n / 2) i j := by
  obtain ⟨i,hi⟩ := a.flip.one r l
  obtain ⟨j,hj⟩ := a.one l r
  obtain ⟨m,g⟩ := a.clean hi.width hj.width
  have h := a.fit l r
  rw [mul_div_cancel₀ _ two_ne_zero,side_bias] at h
  exact ⟨h.1,i,j,hi,hj,m,g,h.2⟩

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
