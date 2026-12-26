/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPrimeSigns

/-!
# The other case of the rational tie obstruction

When neither exponent is negative, the silence weight has the exponent
of two. The first entropy equation forces the exponent of pr strictly
positive. The second would then give two equal positive rationals whose
prime exponents lie on opposite sides of the cutoff.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Arithmetic
open Real Set LogRelation

variable {ℓ : ℕ} [Fact ℓ.Prime] {p q r : ℚ}

namespace Balance
variable (h : Balance ℓ p q r)
include h

private theorem reply_ge (b : 0 ≤ ord ℓ (p * q)) (c : 0 ≤ ord ℓ (p * r)) :
    -ord ℓ p ≤ ord ℓ (u p q r) := by
  rw [h.reply]
  rw [ord_mul h.hp.1.ne' h.hr.1.ne'] at c
  linarith only [c,complement_nonneg (inside (flip h.hp) h.hq)
    (show 0 ≤ ord ℓ ((1-p)*q) by rwa [h.product h.hq])]

private theorem silence_two (b : 0 ≤ ord ℓ (p * q)) (c : 0 ≤ ord ℓ (p * r)) :
    ord ℓ (d p q r) = ord ℓ 2 := by
  have x : ord ℓ 2 < ord ℓ q := by
    rw [ord_mul h.hp.1.ne' h.hq.1.ne'] at b
    linarith only [b,h.prime]
  have y : ord ℓ 2 < ord ℓ (u p q r) := h.prime.trans_le (h.reply_ge b c)
  have z : 0 < 2 - q := by linarith only [h.hq.2]
  have f : ord ℓ (2 - q) = ord ℓ 2 := by
    rw [ord_sub two_ne_zero h.hq.1.ne' z.ne' x.ne,min_eq_left x.le]
  rw [d,ord_sub z.ne' h.hu.1.ne' h.hd.ne' (by rw [f]; exact y.ne),f,min_eq_left y.le]

private theorem strict_second (b : 0 ≤ ord ℓ (p * q)) (c : 0 ≤ ord ℓ (p * r)) :
    0 < ord ℓ (p * r) := by
  have z := h.cost
  rw [weight,h.silence_two b c,h.reply,rightCost,binary,binary,h.product h.hq,
    ord_mul h.hp.1.ne' h.hq.1.ne'] at z
  have v := mul_nonneg (flip (inside h.hp h.hq)).1.le
    (complement_nonneg (inside h.hp h.hq) b)
  have a : 0 < 1 - (1-p)*q - u p q r := by
    rw [u,← mul_one_sub]
    exact mul_pos (flip (inside (flip h.hp) h.hq)).1 (flip h.hr).1
  have w := mul_nonneg a.le (complement_nonneg (inside (flip h.hp) h.hq)
    (show 0 ≤ ord ℓ ((1-p)*q) by rwa [h.product h.hq]))
  have k := mul_lt_mul_of_pos_left h.prime h.hd
  rw [d] at z k
  rw [ord_mul h.hp.1.ne' h.hr.1.ne']
  apply pos_of_mul_pos_right _ h.hu.1.le
  linarith only [z,k,v,w]

private theorem impossible {a m : ℚ} (ha : 0 < a) (high : -ord ℓ p ≤ ord ℓ a)
    (int : ∃ z : ℤ, m = z) (sil : ord ℓ (d p q r) = ord ℓ 2)
    (eq : a * m = d p q r * (-ord ℓ p - ord ℓ 2)) : False := by
  have e := sub_pos.mpr h.prime
  have pos : 0 < m := pos_of_mul_pos_right (eq.symm ▸ mul_pos h.hd e) ha.le
  have k := congrArg (ord ℓ) eq
  rw [ord_mul ha.ne' pos.ne',ord_mul h.hd.ne' e.ne',sil] at k
  have lt := (ord_int (ℓ := ℓ) ⟨-padicValRat ℓ p - padicValRat ℓ 2,by simp [ord]⟩ e).2
  linarith only [lt,(ord_int (ℓ := ℓ) int pos).1,high,k]

theorem not_nonnegative (b : 0 ≤ ord ℓ (p * q)) (c : 0 ≤ ord ℓ (p * r)) : False := by
  have sil := h.silence_two b c
  have z := h.cost
  rw [weight,sil,h.reply,h.equal,h.left_pos (h.strict_second b c),
    ord_mul h.hp.1.ne' h.hr.1.ne'] at z
  have eq : q * ord ℓ (p * q) + u p q r * ord ℓ (1 - (1-p)*q) =
      d p q r * (-ord ℓ p - ord ℓ 2) := by
    rw [ord_mul h.hp.1.ne' h.hq.1.ne',d]
    rw [d] at z
    linarith only [z]
  rcases b.eq_or_lt with k|k
  · rw [← k,mul_zero,zero_add] at eq
    exact h.impossible h.hu.1 (h.reply_ge b c) ⟨_,rfl⟩ sil eq
  rw [complement_zero (inside (flip h.hp) h.hq) (by rwa [h.product h.hq]),mul_zero,
    add_zero] at eq
  rw [ord_mul h.hp.1.ne' h.hq.1.ne'] at b
  exact h.impossible h.hq.1 (by linarith only [b]) ⟨_,rfl⟩ sil eq

end Balance

end Rati.Condensation.NoisyParity.Masks.Priority.Arithmetic
