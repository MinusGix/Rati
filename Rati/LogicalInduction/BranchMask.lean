/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchWindows
import Rati.LogicalInduction.BranchTarget
import Rati.LogicalInduction.BranchSwitches

/-!
# A display that tracks the previous answer

To hide a safe market from a causal response, show the midpoint biased
by exactly today's gap toward the preceding bit. First form an ideal
quote with hindsight. Orient the line in the direction of that bit.
The display permits every possible ideal quote except for a short
interval at the opposite end. Clamp the quote to the permitted interval.
-/

namespace Rati.LogicalInduction.Branching.Display.Mask

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S T : ℕ → R} {D : Rule R} {F : (ℕ → R) → Path} {P : Market Unit R}
  {x y : Path} {L i j n : ℕ} {w : R} {δ : ℕ → R} {a : ℕ → ℕ} {s : Set ℕ}
  {r c g v e : R} {b : Bool}

/-- Positive is toward the given bit. -/
def orient (b : Bool) (v : R) := if b then v else -v

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem orient_twice (b : Bool) (v : R) : orient b (orient b v) = v := by
  cases b <;> simp [orient]

omit [IsStrictOrderedRing R] in
theorem orient_abs (b : Bool) (v : R) : |orient b v| = |v| := by
  cases b <;> simp [orient]

omit [IsStrictOrderedRing R] in
theorem orient_distance (b : Bool) (v w : R) :
    |orient b v - orient b w| = |v - w| := by
  cases b <;> simp [orient, neg_add_eq_sub, abs_sub_comm]

/-- Where the ideal quote lies relative to the displayed direction. -/
def displacement (R : Type*) [Field R] (x : Path) (i : ℕ) :=
  orient (echo x i) (target R x i () - center R x i)

theorem bounded (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : Path) (i : ℕ) : |displacement R x i| ≤ 2/3 * radius R i := by
  rw [displacement, orient_abs]
  exact target_error R x i

/-- Public, using only bits strictly before the current date. -/
def tape (δ : ℕ → R) : Rule R := fun x i =>
  center R x i + orient (echo x i) (gap δ i * radius R i)

omit [IsStrictOrderedRing R] in
theorem online (δ : ℕ → R) : Online (tape δ) := by
  intro x y i h
  unfold tape
  rw [center_online R x y i h, echo_online x y i h]

/-- Disallowed oriented displacements are strictly below this level. -/
def edge (δ : ℕ → R) (i : ℕ) := (2 * gap δ i - 2/3) * radius R i

def active (δ : ℕ → R) (x : Path) : Set ℕ :=
  {i | displacement R x i < edge δ i}

/-- The actual price paid. -/
def clipped (δ : ℕ → R) (x : Path) : Market Unit R :=
  fun i => payoff (center R x i + orient (echo x i) (max (edge δ i) (displacement R x i)))

theorem compatible (nn : ∀ i, 0 ≤ δ i) (x : Path) : Matches δ (tape δ x) (clipped δ x) := by
  intro i
  have pos := (radius_pos R i).le
  have g := mul_le_mul_of_nonneg_right (show 2/3 - δ i ≤ gap δ i from le_max_right ..) pos
  have l := mul_le_mul_of_nonneg_right
    (show gap δ i ≤ 2/3 from max_le (by norm_num) (sub_le_self _ (nn i))) pos
  have u := (abs_le.mp (bounded R x i)).2
  have h := mul_nonneg (nn i) pos
  unfold clipped payoff tape edge
  rw [add_sub_add_left_eq_sub, orient_distance, abs_le]
  constructor
  · linarith [le_max_left ((2 * gap δ i - 2/3) * radius R i) (displacement R x i)]
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith)

/-- Clipping is free when inactive, and otherwise costs at most the
gap, measured in units of interval width. -/
theorem difference (δ : ℕ → R) (x : Path) (i : ℕ) :
    |target R x i () - clipped δ x i ()| ≤
      (active δ x).indicator (gap δ) i * (2 * radius R i) := by
  classical
  have eq : target R x i () =
      center R x i + orient (echo x i) (displacement R x i) := by
    rw [displacement, orient_twice, add_sub_cancel]
  rw [eq, clipped, payoff, add_sub_add_left_eq_sub, orient_distance]
  by_cases h : i ∈ active δ x
  · rw [Set.indicator_of_mem h]
    change displacement R x i < edge δ i at h
    rw [max_eq_left h.le, abs_of_neg (sub_neg.mpr h), edge]
    linarith [(abs_le.mp (bounded R x i)).1]
  rw [Set.indicator_of_notMem h]
  change ¬ displacement R x i < edge δ i at h
  simp [max_eq_right (le_of_not_gt h)]

end Rati.LogicalInduction.Branching.Display.Mask
