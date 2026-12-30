/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchReading

/-!
# Reading the side of a branch from rounded prices

After i positive steps the midpoint is an odd multiple of 4^(-i).
Rounding down to 2i binary places therefore preserves the exact side.
Nearest rounding with ties upward has that property at 2i−1 places.
At 2i places it instead maps the entire central interval to the midpoint.
At finer precision its absolute error is at most half the radius.
-/

namespace Rati.LogicalInduction.Branching.Display.Reading

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {i : ℕ} {x : Path} {p : R} {k : ℕ → ℕ}

private theorem scaled_radius (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (i : ℕ) : (2 : R) ^ (2 * i) * radius R i = 1 / 2 := by
  rw [radius, pow_mul, mul_left_comm, ← mul_pow]
  norm_num

private theorem scaled_step (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : Path) (i : ℕ) :
    (2 : R) ^ (2 * (i + 1)) * center R x (i + 1) =
      4 * ((2 : R) ^ (2 * i) * center R x i) + if x i then 1 else -1 := by
  rw [center, Nat.mul_succ, pow_add]
  split <;> linarith only [scaled_radius R i]

/-- In units of the diameter the midpoint is an odd integer after day zero. -/
theorem center_odd (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : Path) (hi : 0 < i) :
    ∃ z : ℤ, (2 : R) ^ (2 * i) * center R x i = 2 * (z : R) + 1 := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [scaled_step R x 0]
    split
    · exact ⟨1, by norm_num [center]⟩
    exact ⟨0, by norm_num [center]⟩
  | succ i _ ih =>
    obtain ⟨z, hz⟩ := ih
    rw [scaled_step, hz]
    split
    · exact ⟨4 * z + 2, by push_cast; ring⟩
    exact ⟨4 * z + 1, by push_cast; ring⟩

private theorem central (hp : |p - center R x i| ≤ 2 / 3 * radius R i) :
    let a := (2 : R) ^ (2 * i)
    a * center R x i - 1 / 3 ≤ a * p ∧ a * p ≤ a * center R x i + 1 / 3 := by
  obtain ⟨lo, hi⟩ := abs_le.mp hp
  have pos : 0 ≤ (2 : R) ^ (2 * i) := by positivity
  constructor
  · linarith only [scaled_radius R i, mul_le_mul_of_nonneg_left lo pos]
  linarith only [scaled_radius R i, mul_le_mul_of_nonneg_left hi pos]

private theorem reads_of_cut {M : ℕ → R → R}
    (test : ∀ x p, M i p < center R x i ↔ p < center R x i) : Reads M i := by
  intro x p
  simp only [test x p]
  split <;> linarith [radius_pos R i]

variable [FloorRing R]

/-- Round down on a grid with k i binary places. -/
def down (k : ℕ → ℕ) (i : ℕ) (p : R) : R :=
  (⌊(2 : R) ^ k i * p⌋ : R) / (2 : R) ^ k i

/-- Round to the nearest point on the same grid, with ties upward. -/
def nearest (k : ℕ → ℕ) (i : ℕ) (p : R) : R :=
  (⌊(2 : R) ^ k i * p + 1 / 2⌋ : R) / (2 : R) ^ k i

/-- The comparison is exact if c lies on a boundary between reports. -/
private theorem boundary {s b c : R} (pos : 0 < s) (lo : 0 ≤ b) (hi : b < 1)
    (z : ℤ) (eq : s * c + b = z) (p : R) :
    (⌊s * p + b⌋ : R) / s < c ↔ p < c := by
  have cut (n : ℤ) : (n : R) < s * c ↔ n < z := by
    constructor
    · intro h
      apply (Int.cast_lt (R := R)).mp
      linarith
    intro h
    have e : (n : R) + 1 ≤ z := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith
  rw [div_lt_iff₀' pos, cut, Int.floor_lt, ← eq, add_lt_add_iff_right,
    mul_lt_mul_iff_right₀ pos]

/-- At a coarser precision all cell boundaries have even coordinates
in units of the current diameter. The central prices lie strictly between
the even numbers surrounding the odd midpoint. -/
private theorem coarse {s b d : R} (hi : 0 < i) (pos : 0 < d)
    (factor : d * s = (2 : R) ^ (2 * i))
    (even : ∀ z : ℤ, ∃ w : ℤ, d * ((z : R) - b) = 2 * (w : R))
    (hp : |p - center R x i| ≤ 2 / 3 * radius R i) :
    ⌊s * p + b⌋ = ⌊s * center R x i + b⌋ := by
  obtain ⟨n, odd⟩ := center_odd R x hi
  obtain ⟨low, high⟩ := central hp
  have side (z : ℤ) : (z : R) ≤ s * p + b ↔ (z : R) ≤ s * center R x i + b := by
    obtain ⟨w, hw⟩ := even z
    have units (q : R) : (z : R) ≤ s * q + b ↔ 2 * (w : R) ≤ (2 : R) ^ (2 * i) * q := by
      rw [← sub_le_iff_le_add, ← mul_le_mul_iff_right₀ pos, hw, ← mul_assoc, factor]
    rw [units, units]
    rcases le_or_gt w n with e | e
    · have le : (w : R) ≤ n := Int.cast_le.mpr e
      constructor <;> intro _ <;> linarith only [le, odd, low]
    have lt : (n : R) + 1 ≤ w := by exact_mod_cast Int.add_one_le_iff.mpr e
    constructor <;> intro h <;> linarith only [lt, odd, high, h]
  exact le_antisymm (Int.le_floor.mpr ((side _).mp (Int.floor_le _)))
    (Int.le_floor.mpr ((side _).mpr (Int.floor_le _)))

/-- At or above the diameter precision, downward rounding preserves
the midpoint comparison on arbitrary transaction prices. -/
theorem down_side (hi : 0 < i) (fine : 2 * i ≤ k i) (x : Path) (p : R) :
    down k i p < center R x i ↔ p < center R x i := by
  obtain ⟨n, odd⟩ := center_odd R x hi
  let t := k i - 2 * i
  have e : k i = t + 2 * i := (Nat.sub_add_cancel fine).symm
  have align : (2 : R) ^ k i * center R x i + 0 = ((2 : ℤ) ^ t * (2 * n + 1) : ℤ) := by
    rw [e, pow_add, mul_assoc, odd, add_zero]
    push_cast
    rfl
  simpa only [down, add_zero] using boundary (by positivity) le_rfl zero_lt_one _ align p

theorem down_reads (hi : 0 < i) (fine : 2 * i ≤ k i) : Reads (down (R := R) k) i :=
  reads_of_cut (down_side hi fine)

theorem down_blind (hi : 0 < i) (few : k i < 2 * i) : Blind (down (R := R) k) i := by
  intro x p hp
  let t := 2 * i - (k i + 1)
  have e : t + 1 + k i = 2 * i := by unfold t; omega
  have factor : (2 : R) ^ (t + 1) * 2 ^ k i = (2 : R) ^ (2 * i) := by
    rw [← pow_add, e]
  have even (z : ℤ) : ∃ w : ℤ, (2 : R) ^ (t + 1) * ((z : R) - 0) = 2 * (w : R) := by
    refine ⟨2 ^ t * z, ?_⟩
    rw [pow_succ', sub_zero, mul_assoc]
    push_cast
    rfl
  have eq := coarse hi (by positivity) factor even hp
  simp only [add_zero] at eq
  rw [down, down, eq]

/-- A midpoint is a tie between two reports at exactly 2i−1 places.
The upward tie rule places the cutoff at the midpoint itself. -/
theorem nearest_side (hi : 0 < i) (tie : k i = 2 * i - 1) (x : Path) (p : R) :
    nearest k i p < center R x i ↔ p < center R x i := by
  obtain ⟨n, odd⟩ := center_odd R x hi
  have e : 2 * i = k i + 1 := by omega
  rw [e, pow_succ'] at odd
  have align : (2 : R) ^ k i * center R x i + 1 / 2 = ((n + 1 : ℤ) : R) := by
    push_cast
    linarith
  exact boundary (by positivity) (by norm_num) (by norm_num) _ align p

/-- Above diameter precision, the entire rounding error is at most half
a radius. This bound also covers reports outside the evidence interval. -/
theorem nearest_error (fine : 2 * i < k i) (p : R) :
    |nearest k i p - p| ≤ radius R i / 2 := by
  have pos : 0 < (2 : R) ^ k i := by positivity
  have scale : 1 ≤ (2 : R) ^ k i * radius R i := by
    have e := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : R) ≤ 2) fine) (radius_pos R i).le
    rw [pow_succ', mul_assoc, scaled_radius] at e
    linarith
  rw [nearest, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀' pos]
    linarith only [scale, Int.lt_floor_add_one ((2 : R) ^ k i * p + 1 / 2)]
  rw [sub_le_iff_le_add, div_le_iff₀' pos]
  linarith only [scale, Int.floor_le ((2 : R) ^ k i * p + 1 / 2)]

theorem nearest_reads (hi : 0 < i) (good : k i = 2 * i - 1 ∨ 2 * i < k i) :
    Reads (nearest (R := R) k) i := by
  rcases good with tie | fine
  · exact reads_of_cut (nearest_side hi tie)
  intro x p
  obtain ⟨lo, high⟩ := abs_le.mp (nearest_error fine p)
  split <;> linarith

/-- At diameter precision the whole central interval rounds to its
midpoint, including the endpoints of the ideal price range. -/
theorem nearest_center (hi : 0 < i) (hit : k i = 2 * i)
    (hp : |p - center R x i| ≤ 2 / 3 * radius R i) : nearest k i p = center R x i := by
  obtain ⟨n, odd⟩ := center_odd R x hi
  obtain ⟨lo, high⟩ := central hp
  have eq : ⌊(2 : R) ^ (2 * i) * p + 1 / 2⌋ = 2 * n + 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [nearest, hit, eq, div_eq_iff (by positivity), mul_comm (center R x i)]
  push_cast
  exact odd.symm

theorem nearest_blind (hi : 0 < i) (bad : k i < 2 * i - 1 ∨ k i = 2 * i) :
    Blind (nearest (R := R) k) i := by
  intro x p hp
  rcases bad with few | hit
  · let t := 2 * i - (k i + 2)
    have e : t + 2 + k i = 2 * i := by unfold t; omega
    have factor : (2 : R) ^ (t + 2) * 2 ^ k i = (2 : R) ^ (2 * i) := by
      rw [← pow_add, e]
    have even (z : ℤ) : ∃ w : ℤ, (2 : R) ^ (t + 2) * ((z : R) - 1 / 2) = 2 * (w : R) := by
      refine ⟨2 ^ t * (2 * z - 1), ?_⟩
      rw [pow_add]
      push_cast
      ring
    rw [nearest, nearest, coarse hi (by positivity) factor even hp]
  rw [nearest_center hi hit hp]
  exact (nearest_center hi hit (by
    rw [sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (radius_pos R i).le)).symm

end Rati.LogicalInduction.Branching.Display.Reading
