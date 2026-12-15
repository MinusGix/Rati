/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.CalibrationMemory

/-!
# A single checksum can identify a changed convention

If the scene size is odd and the parity of the number of physical
changes is known, a parity bit suffices. No particular feature has
to remain fixed.
-/

@[expose] public section

namespace Rati.Physics.Calibration

open Finset

variable {I : Type} [Fintype I]

def ones (x : Pattern I) : ℕ := (univ.filter fun i => x i = true).card

def parity (x : Pattern I) : Bool := decide (ones x % 2 = 1)

/-- Each shared one contributes twice to the sum of the two populations. -/
theorem count_pair (x y : Pattern I) :
    ones x + ones y = hammingDist x y +
      2 * (univ.filter fun i => x i = true ∧ y i = true).card := by
  simp only [ones, hammingDist, card_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp

theorem parity_dist (x y : Pattern I) :
    (parity x ^^ parity y) = decide (hammingDist x y % 2 = 1) := by
  have := count_pair x y
  unfold parity
  by_cases a : ones x % 2 = 1 <;> by_cases b : ones y % 2 = 1 <;>
    simp [a, b] <;> omega

theorem parity_read (odd : Fintype.card I % 2 = 1) (x : Pattern I) (k : Bool) :
    parity (interpret k x) = (parity x ^^ k) := by
  cases k
  · simp
  · have p := parity_dist (interpret true x) x
    have dist := opposite_dist x x
    rw [hammingDist_self, zero_add] at dist
    rw [dist, odd] at p
    cases a : parity (interpret true x) <;> cases b : parity x <;> simp_all

/-- k is any representative of the known parity of the change count. -/
def compareParity (k : ℕ) (saved now : Bool) (y : Pattern I) : Bool :=
  ((saved ^^ now) ^^ parity y) ^^ decide (k % 2 = 1)

theorem parity_correct (odd : Fintype.card I % 2 = 1) (k : ℕ)
    (raw : Pattern I) (old now : Bool) (y : Pattern I)
    (ok : hammingDist (interpret old raw) y % 2 = k % 2) :
    compareParity k (parity raw) now y = (old ^^ now) := by
  unfold compareParity
  rw [← ok, ← parity_dist, parity_read odd]
  cases parity raw <;> cases parity y <;> cases old <;> cases now <;> rfl

theorem parity_calibrates (odd : Fintype.card I % 2 = 1) (k : ℕ)
    (K : ℕ → Prop) (can : ∃ n, K n ∧ n ≤ Fintype.card I)
    (known : ∀ n, K n → n % 2 = k % 2) :
    Calibrates (changes I K can) parity :=
  ⟨compareParity k, fun raw old now y h => parity_correct odd k raw old now y (known _ h)⟩

theorem parity_exact (odd : Fintype.card I % 2 = 1) (k : ℕ) (fit : k ≤ Fintype.card I) :
    Calibrates (exactly I k fit) parity :=
  parity_calibrates odd k (· = k) _ (by rintro n rfl; rfl)

end Rati.Physics.Calibration
