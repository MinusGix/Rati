/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroups
import Rati.LogicalInduction.UniversalClock

/-!
# Publishing one complete round at a time

Assign each claim a round later than its index. Round k reads the
enabled claims from dates k² through k²+k−1 of the coordinate scan.
Publish the whole snapshot at (k+1)². A reply consistent with zero
is stored as zero, so silent claims need no advance identification.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}

variable {block : ℕ → ℕ} {y z : ℕ → R}

/-- The second index of the scan is the number of the round. -/
def readDate (k j : ℕ) := Nat.pair j k

theorem slot_date (k j : ℕ) : Refresh.slot (readDate k j) = j := by
  simp [Refresh.slot, readDate]

theorem read_bounds (lt : j < k) : k ^ 2 ≤ readDate k j ∧ readDate k j < (k + 1) ^ 2 := by
  unfold readDate
  refine ⟨?_, (Nat.pair_lt_max_add_one_sq j k).trans_le ?_⟩
  · simp [Nat.pair, lt, pow_two]
  rw [max_eq_right lt.le]

theorem rounds : StrictMono (fun k : ℕ => k ^ 2) := by
  intro m n h
  simp only [pow_two]
  exact Nat.mul_self_lt_mul_self h

/-- The last round published, with round zero also used initially. -/
def last (n : ℕ) := Nat.sqrt n - 1

theorem last_mono : Monotone last :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.sqrt_le_sqrt h) _

theorem last_late (i : ℕ) : ∃ n, i ≤ last n := by
  refine ⟨(i+1)*(i+1), ?_⟩
  unfold last
  rw [Nat.sqrt_eq]
  exact le_rfl

theorem published (pos : 0 < last n) : (last n + 1) ^ 2 ≤ n := by
  unfold last at *
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.sqrt n), pow_two]
  exact Nat.sqrt_le n

/-- Keep zero whenever the reply's interval contains zero. -/
def clip (y : ℕ → R) (i : ℕ) : R :=
  if |y i| ≤ (1 / 2 : R) ^ i then 0 else y i

/-- Publish a common round for all claims made visible so far. -/
def snapshot (block : ℕ → ℕ) (y : ℕ → R) : Market ℕ R :=
  fun k j => if block j ≤ k then clip y (readDate k j) else 0

def decode (block : ℕ → ℕ) (y : ℕ → R) : Market ℕ R := snapshot block y ∘ last

omit [IsStrictOrderedRing R] in
theorem causal (late : ∀ j, j < block j) : Probe.Causal (decode (R := R) block) := by
  intro y z n same
  funext j
  simp only [decode, Function.comp_apply, snapshot]
  split
  · next on =>
    have h := (late j).trans_le on
    have before := (read_bounds h).2.trans_le (published (Nat.zero_lt_of_lt h))
    simp only [clip, same _ before.le]
  rfl

end Rati.LogicalInduction.Universal.Groups
