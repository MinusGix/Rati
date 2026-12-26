/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUnitPrice
import Rati.Condensation.ParityVeto

/-!
# A veto works over an explicit range of mark probabilities

A mark at the information scale can be enlarged. This buys
more than one whole step in the size of a uniform mask.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

namespace Veto
variable {n : Noise} {a : ℝ}

/-- One mark can have a little more mass than the entropy scale.
The bound is written without reciprocals. -/
structure Window (n : Noise) (a : ℝ) : Prop extends MarkRange n a where
  close : (a - scale n) * depth n ≤ 2 * a * information n + a * scale n / 2

namespace Window
variable (h : Window n a)
include h

theorem gain : envelope a ≤ information n + 2 * a * information n + a * scale n / 2 := by
  have t := envelope_gap h.pos (scale_mem n).1
  rw [scale_eq,← depth] at t
  linarith only [t,h.close]

theorem info : a * (depth n + 0.99) ≤ information n := by
  have p := h.pos
  have t := (scale_mem n).1
  have d : 8 ≤ depth n := VeryHigh.deep h.weak
  have u : (a - scale n) * depth n ≤ 0.003 * a := by
    linarith only [h.close,mul_le_mul_of_nonneg_left (info_small h.weak) p.le,
      mul_le_mul_of_nonneg_left (VeryHigh.small h.weak) p.le,p]
  linarith only [u,info_depth n,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr h.lower),p]

theorem penalty :
    information n * a < charge n.p (2 * a) (2 * a) ∧
      charge n.p (2 * a) (2 * a) < information n := by
  let x := a * (1 + corr n)
  have hx : x ∈ Ioc (0 : ℝ) (1 / 2) :=
    (h.toMarkRange.cond ⟨by linarith only [corr_pos n],le_rfl⟩).1
  have p := h.pos
  have k : x ≤ 2 * a := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_left (corr_lt n).le p.le]
  have b : a * 144 ≤ corr n := by
    linarith only [h.upper,VeryHigh.scale_corr h.weak]
  have g : information n < binEntropy x := by
    have l := envelope_gap p hx.1
    have z : x - a = a * corr n := by unfold x; ring
    rw [z] at l
    have t := log_small hx.1 (by linarith only [k,h.small])
    have r : information n ≤ envelope a := h.cost.trans_eq (unitPrice_mul a)
    have s := (entropy_bounds ⟨hx.1.le,show x ≤ 1 by linarith only [hx.2]⟩).1
    linarith only [l,r,s,mul_le_mul_of_nonneg_left t (mul_pos p (corr_pos n)).le,
      mul_le_mul_of_nonneg_left b p.le,pow_le_pow_left₀ hx.1.le k 2,pow_pos p 2]
  rw [charge,mul_div_cancel_left₀ _ two_ne_zero,
    show (1 - n.p) * (2 * a) = x by unfold x corr; ring]
  refine ⟨by rw [mul_comm]; exact mul_lt_mul_of_pos_left g p,?_⟩
  have l : binEntropy x ≤ 1 := (binEntropy_le_log_two).trans (by linarith only [ln_two.2])
  linarith only [h.info,mul_le_mul_of_nonneg_left l p.le,
    mul_pos p (depth_pos n),mul_le_mul_of_nonneg_left (VeryHigh.deep h.weak) p.le,p]

theorem first :
    side n.p (2 * a) - charge n.p (2 * a) (2 * a) < information n := by
  linarith only [h.penalty.1,h.gain,h.side_bounds.2,
    mul_le_mul_of_nonneg_left h.lower h.pos.le]

theorem joint : side n.p (2 * a) < binEntropy (Priority.second n.p (2 * a) (2 * a)) := by
  let v := 1 - a * (1 + corr n)
  let x := a * v
  have p := h.pos
  have l : 0.999 ≤ v := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_left h.weak p.le,h.small]
  have top : v ≤ 1 := sub_le_self _ (mul_nonneg p.le (by linarith only [corr_pos n]))
  have r : 0 < v := by linarith only [l]
  have q : 0 < x := mul_pos p r
  have u : x ≤ a := mul_le_of_le_one_right p.le top
  have inv : v⁻¹ ≤ 1.01 := by
    rw [← one_div,div_le_iff₀ r]
    linarith only [l]
  have logx : -log x ≤ depth n + 0.01 := by
    rw [show x = a * v from rfl,log_mul p.ne' r.ne']
    have le := h.price_le
    unfold unitPrice at le
    linarith only [le,inv,one_sub_inv_le_log_of_pos r]
  have price : (1 + corr n) * -log x ≤ depth n + 0.42 := by
    linarith only [logx,corr_depth h.weak,corr_pos n,
      mul_le_mul_of_nonneg_left logx (corr_pos n).le]
  have gap := envelope_gap p q
  rw [show x - a = -(a ^ 2 * (1 + corr n)) by unfold x v; ring] at gap
  have b := (entropy_quadratic ⟨q.le,show x ≤ 1 / 2 by linarith only [u,h.small]⟩).1
  rw [show Priority.second n.p (2 * a) (2 * a) = x by unfold Priority.second x v corr; ring]
  linarith only [h.side_bounds.2,b,gap,mul_le_mul_of_nonneg_left price (sq_nonneg a),
    mul_le_mul_of_nonneg_left h.info p.le,pow_le_pow_left₀ q.le u 2,pow_pos p 2]

end Window
end Veto

end Rati.Condensation.NoisyParity.Masks.Weak
