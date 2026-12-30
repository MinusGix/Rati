/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBand
import Rati.LogicalInduction.EffectiveMovingGate

/-!
# The price window over an unsettled claim

The fee assigned to a date can pay for the missing discounts of
every purchase still exposed on that date. For the fresh-claim
stream a purchase of claim j at n is exposed on [n,j].

To use the moving-signal results, give the same answer for all
permitted quotes and a separate answer to each other quote. A
singleton answer cannot be dense on a nonempty interval.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Band

open Profile (Bits Path)
open Profile.Syntax (Code Feature Legal)
open OpenFrontier Universal.Effective
open Adaptive (Policy)
open Rati.LogicalInduction.Compact.Existence (Admits Prices)
variable {D : Prices} {A : Set ℚ} {P : Path} {u : Bits}
  {k i n : ℕ} {c : ℚ}
open Universal (FiniteCost)
variable {M : ℕ → Set ℚ} {a : ℕ → ℚ} {l r : ℚ}

def Window (A : Set ℚ) (a c : ℚ) :=
  ∀ l r, a < l → l < r → r < c → ∃ p ∈ A, l < 1 - p ∧ 1 - p < r

def Room (D : Prices) :=
  ∃ c, 0 < c ∧ c ≤ 1 ∧ ∃ a : ℕ → ℚ, FiniteCost a ∧
    ∀ n j, n ≤ j → Window (D n j) (∑ t ∈ Ico n (j+1), a t) c

def Itinerary (s t : ℕ → ℕ) :=
  (∀ i, s i ≤ t i) ∧ ∀ i, t i < s (i+1)

open Classical in
noncomputable def test (M : ℕ → Set ℚ) (n : ℕ) (d : ℚ) : Option ℚ :=
  if 1 - d ∈ M n then none else some d

theorem allowed (fit : P n n ∈ M n) : test M n (Diagonal.discount P n) = none := by
  simp [test, Diagonal.discount, fit]

theorem dense_iff :
    (∃ b, Signal.DenseAnswer (test M n) l r b) ↔ Window (M n) l r := by
  classical
  constructor
  · rintro ⟨b, dense⟩ x y lo gap hi
    obtain ⟨m, left, right⟩ := exists_between gap
    obtain ⟨d, low, mid, h⟩ := dense x m lo left (right.trans hi)
    obtain ⟨e, high, _, h'⟩ := dense m y (lo.trans left) right hi
    refine ⟨1 - d, ?_, by simpa using low, by simpa using mid.trans right⟩
    by_contra miss
    rw [test, ite_eq_right miss] at h
    rw [test, ← h] at h'
    split at h'
    · contradiction
    exact (mid.trans high).ne (Option.some.inj h'.symm)
  intro dense
  refine ⟨none, fun x y lo gap hi => ?_⟩
  obtain ⟨p, fit, left, right⟩ := dense x y lo gap hi
  exact ⟨1 - p, left, right, by simp [test, fit]⟩

theorem windows_iff :
    Moving.Windows (test M) ↔
      ∃ c, 0 < c ∧ c ≤ 1 ∧ ∃ a : ℕ → ℚ, FiniteCost a ∧ ∀ n, Window (M n) (a n) c := by
  simp only [Moving.Windows, dense_iff]

end Band

end Rati.LogicalInduction.Compact
