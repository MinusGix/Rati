/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagTouch

/-!
# Five comparisons for withholding announcements

At a full row the assigned entropy is paid by the chord. At every
other endpoint allow the full binary assignment. Only the kink at
p needs the entropy estimate that keeps the silent atom separate.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
open Real Set Rati.Learning

variable {p θ c K x y r a b w δ τ : ℝ} {A : Side}

def lost (p a b w : ℝ) := min p w * a + (w - min p w) * b

def crowded (p c : ℝ) := negMulLog p + negMulLog c + negMulLog (max (1 - c - p) 0)

structure Clearance (p θ c y r a b : ℝ) : Prop where
  owner_p : p * a ≤ dominant r p
  owner_c : lost p a b (1 - c) ≤ dominant r (1 - c)
  reply_p : p * a + r * binEntropy (2 * (1 - p) * y) ≤ negMulLog p + r * crowded p c
  reply_c : lost p a b (1 - c) + r * binEntropy (2 * (1 - p) * y) ≤ binary r (1 - c)
  reply_t : lost p a b (1 - θ) + r * binEntropy (2 * (1 - p) * y) ≤ binary r (1 - θ)

theorem loss_eq (p a b w : ℝ) :
    p * a + (1-p) * b = remaining p a b w + lost p a b w := by
  unfold lost remaining
  rcases le_total w p with l|l
  · rw [min_eq_right l,max_eq_left (sub_nonneg.mpr l)]
    ring
  rw [min_eq_left l,max_eq_right (sub_nonpos.mpr l)]
  ring

private theorem crowded_le (hp : p ≤ 1 / 2) (hc : 1 - c ≤ p) :
    crowded p c ≤ binEntropy p := by
  rw [crowded,max_eq_right (sub_nonpos.mpr hc),negMulLog_zero,add_zero,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact add_le_add le_rfl (atom_anti (by linarith only [hp]) (by linarith only [hc]))

theorem Clearance.rebate (h : Clearance p θ c y A.rate A.off A.on)
    (hr : 0 ≤ A.rate) (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : c ∈ Icc (1 / 2 : ℝ) 1) (hy : 0 ≤ y) (cap : 2 * (1 - p) * y ≤ 1 - c)
    (order : A.on ≤ A.off) (price : A.lower = p * A.off + (1 - p) * A.on)
    (chord : y * τ ≤ A.rate * binEntropy (2 * (1 - p) * y))
    (curve : 2 * δ ≤ A.rate * (2 * (1 - p))) (top : 2 * δ ≤ τ) :
    Rebate p θ c y τ δ A := by
  have pos := mul_nonneg (mul_nonneg zero_le_two
    (show 0 ≤ 1-p by linarith only [hp.2])) hy
  have k : binEntropy (2*(1-p)*y) ≤ binEntropy (1-c) :=
    binEntropy_strictMonoOn.monotoneOn
      ⟨pos,by linarith only [cap,hc.1]⟩ ⟨sub_nonneg.mpr hc.2,by linarith only [hc.1]⟩ cap
  have z : remaining p A.off A.on 0 = A.lower := by
    rw [price,remaining,sub_zero,sub_zero,max_eq_left hp.1.le]
    ring
  have q : A.lower = remaining p A.off A.on p + p*A.off := by
    rw [price,loss_eq p A.off A.on p,lost,min_self,sub_self,zero_mul,add_zero]
  have g := price.trans (loss_eq p A.off A.on (1-c))
  have t := price.trans (loss_eq p A.off A.on (1-θ))
  have equal : packed A.rate c (1-c) = binary A.rate (1-c) := by
    rw [packed,binary,binEntropy_eq_negMulLog_add_negMulLog_one_sub,sub_self,
      negMulLog_zero,add_zero,sub_sub_cancel]
  have pay : A.lower + y * τ ≤ binary A.rate (1-c) + remaining p A.off A.on (1-c) := by
    linarith only [g,h.reply_c,chord]
  refine ⟨order,by linarith only [cap,hc.1],chord,curve,top,⟨?_,?_,?_⟩,
    ⟨?_,by rw [equal]; exact pay,?_⟩,⟨pay,?_,?_⟩⟩
  · simp [dominant,z]
  · linarith only [g,h.owner_c]
  · intro _
    linarith only [q,h.owner_p]
  · rw [packed,z,negMulLog_zero,sub_zero]
    rw [binEntropy_one_sub,binEntropy_eq_negMulLog_add_negMulLog_one_sub c] at k
    linarith only [chord,mul_le_mul_of_nonneg_left k hr]
  · intro e
    have a := h.reply_p
    rw [crowded,max_eq_left (sub_nonneg.mpr e.2)] at a
    rw [packed]
    linarith only [a,q,chord]
  · linarith only [t,h.reply_t,chord]
  intro e
  rw [binary]
  linarith only [q,h.reply_p,chord,
    mul_le_mul_of_nonneg_left (crowded_le hp.2.le e.1) hr]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
