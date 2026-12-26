/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryHidden
import Rati.Condensation.ParityFlagSurplus

/-!
# Bounding the flag widths relative to a diagonal pin

The same bounds on derivatives work for unequal and equal marks.
Keeping the joint remainder will let us rule out excess width even
when several labels divide the marked intersection.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

/-- All costs fit the diagonal budget at unconditional mark u. -/
structure Contender (u : ℝ) : Prop where
  high : High n
  center : u ∈ Ioc (0 : ℝ) (1 / 58)
  tie : Priority.joint n.p (2 * u) (2 * u) = side n.p (2 * u)
  left : T.cost ≤ side n.p (2 * u)
  right : T.swap.cost ≤ side n.p (2 * u)
  budget : T.joint ≤ side n.p (2 * u)
  cap : T.size + T.swap.size ≤ 0.14

namespace Contender
variable {T} {u x y r : ℝ} {i : I} {j : J} (a : T.Contender u)
include a

theorem flip : T.swap.Contender u :=
  ⟨a.high,a.center,a.tie,a.right,a.left,T.swap_joint.trans_le a.budget,by
    rw [add_comm]; exact a.cap⟩

variable {s C H K c : ℝ}

theorem extra (w : Window s C H K) (hy : T.swap.size ≤ s) :
    max (T.swap.size - u) 0 ≤ C * T.size * T.swap.size + H * T.loss := by
  have p := add_nonneg (mul_nonneg (mul_nonneg w.c T.size_nn) T.swap.size_nn)
    (mul_nonneg w.h T.loss_nn)
  apply max_le _ p
  rcases T.swap.size_nn.eq_or_lt with z|pos
  · exact (sub_nonpos.mpr (z.symm.trans_le a.center.1.le)).trans p
  exact w.extra_from a.center.1 a.high T.size_nn ⟨pos,hy⟩ T.loss_nn
    ((T.coarse_cost a.cap a.high pos).trans a.left)

theorem reserve (w : Window s C H K) (hs : T.size + T.swap.size ≤ s)
    (pos : 0 ≤ c) (low : c ≤ 1 / 2 + (1 - (1 - s)⁻¹)) :
    c * (T.loss + T.swap.loss) + T.room ≤ K / 12 * surplus u T.size T.swap.size := by
  have hi : s < 1 := w.range.2.trans_lt (by norm_num)
  have lt := sub_pos.mpr hi
  have price := low.trans (add_le_add_right ((one_sub_inv_le_log_of_pos lt).trans
    (log_le_log lt (sub_le_sub_left hs 1))) _)
  have b := joint_surplus_from n
    ⟨a.center.1,a.center.2.trans ((by norm_num : (1 : ℝ) / 58 ≤ 0.02).trans w.range.1)⟩
    (by linarith only [hs,T.swap.size_nn] : T.size ≤ s)
    (by linarith only [hs,T.size_nn] : T.swap.size ≤ s) (w.range.2.trans (by norm_num)) w.gain
  linarith only [a.tie,a.budget,b,T.penalty a.cap a.high pos price,
    mul_le_mul_of_nonneg_right a.high.cap
      (mul_nonneg w.k (surplus_nonneg u T.size T.swap.size))]

theorem small : T.size + T.swap.size ≤ 0.05 := by
  have e := a.extra outer_window (by linarith only [a.cap,T.size_nn])
  have f := a.flip.extra outer_window (by change T.size ≤ _; linarith only [a.cap,T.swap.size_nn])
  change max (T.size - u) 0 ≤ 2.3 * T.swap.size * T.size + 2.1 * T.swap.loss at f
  have d := a.reserve outer_window a.cap (c := 1/3) (by norm_num) (by norm_num)
  have r : surplus u T.size T.swap.size ≤ 5 * (T.size + T.swap.size)^2 := by
    rw [surplus] at d ⊢
    linarith only [e,f,d,sq_nonneg (T.size-T.swap.size),T.room_nn,
      mul_nonneg T.size_nn T.swap.size_nn]
  by_contra! lo
  linarith only [r,le_surplus u T.size T.swap.size,a.center.2,a.cap,
    mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr a.cap),lo]

theorem credit (order : T.size ≤ T.swap.size) (excess : u ≤ T.swap.size) :
    0.44 * T.loss + T.room ≤ (2 * 1.12 / 12) * (T.swap.size - u) := by
  have h := a.reserve middle_window a.small (c := 0.44) (by norm_num) (by norm_num)
  rw [surplus,max_eq_left (sub_nonneg.mpr excess)] at h
  have b := max_le (sub_le_sub_right order u) (sub_nonneg.mpr excess)
  linarith only [h,b,T.swap.loss_nn]

theorem other_pos (excess : u < T.swap.size) : 0 < T.size := by
  by_contra! le
  have z := le.antisymm T.size_nn
  have h := a.credit (le.trans T.swap.size_nn) excess.le
  have e := a.extra middle_window (by linarith only [a.small,T.size_nn])
  rw [z,max_eq_left (sub_nonneg.mpr excess.le)] at e
  linarith only [e,h,T.room_nn,excess]

end Contender

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
