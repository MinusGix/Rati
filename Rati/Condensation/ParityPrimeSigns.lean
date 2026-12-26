/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPrime

/-!
# At a denominator prime the two marks are on the same side of the valuation cutoff
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Arithmetic
open Real Set LogRelation

variable {ℓ : ℕ} [Fact ℓ.Prime] {p q r : ℚ}

namespace Balance
variable (h : Balance ℓ p q r)
include h

omit [Fact ℓ.Prime] in
theorem neg : ord ℓ p < 0 := by linarith only [h.prime,ord_two ℓ]

theorem product {a : ℚ} (ha : a ∈ Ioo (0 : ℚ) 1) :
    ord ℓ ((1-p)*a) = ord ℓ (p*a) := by
  rw [ord_mul (flip h.hp).1.ne' ha.1.ne',complement h.hp h.neg,ord_mul h.hp.1.ne' ha.1.ne']

theorem reply :
    ord ℓ (u p q r) = ord ℓ (1 - (1-p)*q) + ord ℓ r :=
  ord_mul (flip (inside (flip h.hp) h.hq)).1.ne' h.hr.1.ne'

theorem right_neg (b : ord ℓ (p * q) < 0) : rightCost ℓ p q = -2 * ord ℓ (p * q) := by
  rw [rightCost,binary_neg (inside h.hp h.hq) b,
    binary_neg (inside (flip h.hp) h.hq) (by rwa [h.product h.hq]),h.product h.hq]
  ring

theorem left_neg (c : ord ℓ (p * r) < 0) : leftCost ℓ p q r = -(2 - q) * ord ℓ (p * r) := by
  rw [leftCost,binary_neg (inside h.hp h.hr) c,
    binary_neg (inside (flip h.hp) h.hr) (by rwa [h.product h.hr]),h.product h.hr]
  ring

theorem right_bound (b : 0 ≤ ord ℓ (p * q)) :
    rightCost ℓ p q ≤ -q * ord ℓ (p * q) := by
  have a := binary_bound (inside h.hp h.hq) b
  have k := binary_bound (inside (flip h.hp) h.hq) (show 0 ≤ ord ℓ ((1-p)*q) by
    rwa [h.product h.hq])
  rw [h.product h.hq] at k
  unfold rightCost
  linarith only [a,k]

theorem left_bound (c : 0 ≤ ord ℓ (p * r)) :
    leftCost ℓ p q r ≤ -u p q r * ord ℓ (p * r) := by
  have a := binary_bound (inside h.hp h.hr) c
  have k := binary_bound (inside (flip h.hp) h.hr) (show 0 ≤ ord ℓ ((1-p)*r) by
    rwa [h.product h.hr])
  rw [h.product h.hr] at k
  unfold leftCost u
  linarith only [a,mul_le_mul_of_nonneg_left k (flip h.hq).1.le]

theorem left_pos (c : 0 < ord ℓ (p * r)) :
    leftCost ℓ p q r = -u p q r * ord ℓ (p * r) := by
  rw [leftCost,binary_pos (inside h.hp h.hr) c,
    binary_pos (inside (flip h.hp) h.hr) (by rwa [h.product h.hr]),h.product h.hr,u]
  ring

theorem cases :
    (ord ℓ (p * q) < 0 ∧ ord ℓ (p * r) < 0) ∨ (0 ≤ ord ℓ (p * q) ∧ 0 ≤ ord ℓ (p * r)) := by
  rcases lt_or_ge (ord ℓ (p * q)) 0 with b|b <;> rcases lt_or_ge (ord ℓ (p * r)) 0 with c|c
  · exact Or.inl ⟨b,c⟩
  · linarith only [h.equal,h.right_neg b,b,h.left_bound c,mul_nonneg h.hu.1.le c]
  · have a : 0 < 2-q := by linarith only [h.hq.2]
    linarith only [h.equal,h.left_neg c,mul_neg_of_pos_of_neg a c,
      h.right_bound b,mul_nonneg h.hq.1.le b]
  exact Or.inr ⟨b,c⟩

end Balance

end Rati.Condensation.NoisyParity.Masks.Priority.Arithmetic
