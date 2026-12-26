/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LogPrime
import Rati.Condensation.ParityPriority

/-!
# Two necessary arithmetic identities for a rational three-way tie

Use unnormalized message weights summing to two. This cancels the logarithm
of two and leaves six binary entropy terms across the two equations.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Arithmetic
open Real Set LogRelation

/-- All three probabilities are strictly interior. -/
structure Interior (p q r : ℚ) : Prop where
  hp : p ∈ Ioo (0 : ℚ) 1
  hq : q ∈ Ioo (0 : ℚ) 1
  hr : r ∈ Ioo (0 : ℚ) 1

/-- Twice the second announcement probability. -/
def u (p q r : ℚ) := (1 - (1-p)*q)*r

/-- Twice the probability of no announcement. -/
def d (p q r : ℚ) := 2 - q - u p q r

variable {ℓ : ℕ} [Fact ℓ.Prime] {p q r : ℚ}

theorem inside {a b : ℚ} (ha : a ∈ Ioo (0 : ℚ) 1) (hb : b ∈ Ioo (0 : ℚ) 1) :
    a*b ∈ Ioo (0 : ℚ) 1 :=
  ⟨mul_pos ha.1 hb.1,(mul_lt_of_lt_one_right ha.1 hb.2).trans ha.2⟩

theorem flip {a : ℚ} (ha : a ∈ Ioo (0 : ℚ) 1) : 1-a ∈ Ioo (0 : ℚ) 1 :=
  ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩

namespace Interior
variable (t : Interior p q r)
include t

theorem hu : u p q r ∈ Ioo (0 : ℚ) 1 :=
  inside (flip (inside (flip t.hp) t.hq)) t.hr

theorem hd : 0 < d p q r := by
  unfold d
  linarith [t.hq.2,t.hu.2]

theorem weights :
    (q : ℝ) * log q + (u p q r : ℝ) * log (u p q r) + (d p q r : ℝ) * log (d p q r) =
      2 * log 2 - 2 * entropy p q r := by
  have reply : second p q r = (u p q r : ℝ) / 2 := by simp [second,u]
  have none : 1 - (q : ℝ)/2 - second p q r = (d p q r : ℝ) / 2 := by
    rw [reply,d]; push_cast; ring
  have a : 0 < (q : ℝ) := by exact_mod_cast t.hq.1
  have b : 0 < (u p q r : ℝ) := by exact_mod_cast t.hu.1
  have c : 0 < (d p q r : ℝ) := by exact_mod_cast t.hd
  rw [entropy,none,reply,negMulLog_def]
  simp only [log_div a.ne' two_ne_zero,log_div b.ne' two_ne_zero,log_div c.ne' two_ne_zero]
  rw [d]
  push_cast
  ring

end Interior

def weight (ℓ : ℕ) (p q r : ℚ) :=
  q * ord ℓ q + u p q r * ord ℓ (u p q r) + d p q r * ord ℓ (d p q r)

def rightCost (ℓ : ℕ) (p q : ℚ) :=
  binary ℓ (p*q) + binary ℓ ((1-p)*q)

def leftCost (ℓ : ℕ) (p q r : ℚ) :=
  binary ℓ (p*r) + (1-q)*binary ℓ ((1-p)*r)

/-- What remains of the two entropy balances at a denominator prime of 2p. -/
structure Balance (ℓ : ℕ) (p q r : ℚ) : Prop extends Interior p q r where
  prime : ord ℓ 2 < -ord ℓ p
  equal : rightCost ℓ p q = leftCost ℓ p q r
  cost : weight ℓ p q r = -2 * ord ℓ p - rightCost ℓ p q

theorem balance (t : Interior p q r) (prime : ord ℓ 2 < -ord ℓ p)
    (eq : left p q r = side p q) (jointEq : joint p q r = side p q) :
    Balance ℓ p q r := by
  have b := (tracks_binary ℓ (inside t.hp t.hq)).add
    (tracks_binary ℓ (inside (flip t.hp) t.hq))
  have a := (tracks_binary ℓ (inside t.hp t.hr)).add
    ((tracks_binary ℓ (inside (flip t.hp) t.hr)).mul (1-q))
  have c := (((Tracks.of_log ℓ t.hq.1).mul q).add
    ((Tracks.of_log ℓ t.hu.1).mul (u p q r))).add ((Tracks.of_log ℓ t.hd).mul (d p q r))
  have e := ((tracks_binary ℓ t.hp).mul 2).sub b
  have neg : ord ℓ p < 0 := by linarith [ord_two ℓ]
  refine ⟨t,prime,b.eq a ?_,?_⟩
  · unfold left side at eq
    push_cast
    linarith only [eq]
  have z := c.eq e (by
    rw [t.weights]
    unfold joint at jointEq
    rw [eq] at jointEq
    unfold side at jointEq
    push_cast
    linarith only [jointEq])
  rw [binary_neg t.hp neg] at z
  unfold rightCost weight
  linarith only [z]

end Rati.Condensation.NoisyParity.Masks.Priority.Arithmetic
