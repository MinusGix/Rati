/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPrimeSigns

/-!
# The two conditional mark probabilities cannot have negative prime exponents

Write B and C for the exponents of pq and pr. Equal singleton costs
force C < B < 0. The three-way entropy balance then forces the second
message weight to have exactly the exponent of two. Substituting this
back into the first equation contradicts the size of B - C.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Arithmetic
open Real Set LogRelation

variable {ℓ : ℕ} [Fact ℓ.Prime] {p q r : ℚ}

namespace Balance
variable (h : Balance ℓ p q r)
include h

private theorem silence_high (b : ord ℓ (p * q) < 0)
    (lt : ord ℓ (u p q r) < ord ℓ q) : ord ℓ q < ord ℓ (d p q r) := by
  have z := h.cost
  rw [h.right_neg b,ord_mul h.hp.1.ne' h.hq.1.ne',weight] at z
  by_contra! k
  have a : q + u p q r + d p q r = 2 := by rw [d]; ring
  linarith only [z,mul_lt_mul_of_pos_left lt h.hu.1,mul_le_mul_of_nonneg_left k h.hd.le,
    congrArg (· * ord ℓ q) a]

private theorem reply_two (b : ord ℓ (p * q) < 0) (c : ord ℓ (p * r) < 0) :
    ord ℓ q + ord ℓ (p * r) = ord ℓ 2 := by
  have y : ord ℓ (u p q r) = ord ℓ q + ord ℓ (p * r) := by
    rw [h.reply,complement (inside (flip h.hp) h.hq) (by rwa [h.product h.hq]),
      h.product h.hq,ord_mul h.hp.1.ne' h.hq.1.ne',ord_mul h.hp.1.ne' h.hr.1.ne']
    ring
  have k : ord ℓ (u p q r) < ord ℓ q := by linarith only [y,c]
  have big := h.silence_high b k
  have a : 0 < q + u p q r := add_pos h.hq.1 h.hu.1
  have eq : ord ℓ (q + u p q r) = ord ℓ (u p q r) := by
    rw [ord_add h.hq.1.ne' h.hu.1.ne' a.ne' k.ne',min_eq_right k.le]
  have sum : q + u p q r + d p q r = 2 := by rw [d]; ring
  have m := ord_add a.ne' h.hd.ne' (show q + u p q r + d p q r ≠ 0 by rw [sum]; norm_num)
    (show ord ℓ (q + u p q r) ≠ ord ℓ (d p q r) by rw [eq]; exact (k.trans big).ne)
  rw [sum,eq,min_eq_left (k.trans big).le,y] at m
  exact m.symm

theorem not_negative (b : ord ℓ (p * q) < 0) (c : ord ℓ (p * r) < 0) : False := by
  have eq : q * (-ord ℓ (p * r)) = 2 * (ord ℓ (p * q) - ord ℓ (p * r)) := by
    linarith only [h.equal,h.right_neg b,h.left_neg c]
  have lt : ord ℓ (p * r) < ord ℓ (p * q) := by
    linarith only [eq,mul_pos h.hq.1 (neg_pos.mpr c)]
  have f : 0 ≤ ord ℓ (-ord ℓ (p * r)) := by
    simpa using (ord_diff (show ord ℓ (p * r) < ord ℓ 1 by simpa)).1
  have a := congrArg (ord ℓ) eq
  rw [ord_mul h.hq.1.ne' (neg_pos.mpr c).ne',
    ord_mul two_ne_zero (sub_pos.mpr lt).ne'] at a
  linarith only [a,h.reply_two b c,f,(ord_diff lt).2,b]

end Balance

end Rati.Condensation.NoisyParity.Masks.Priority.Arithmetic
