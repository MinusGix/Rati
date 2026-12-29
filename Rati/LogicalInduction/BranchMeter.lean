/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchReadingWin
import Rati.LogicalInduction.BranchReadingBlind
import Rati.LogicalInduction.BranchGrid

/-!
# Exact bit requirements for dyadic readings

Consider measuring an actual price with `k i` fractional bits at date
`i`. Rounding down gives nested partitions. Rounding to nearest need not.
At one fewer bit than the critical level, the midpoint itself is a cell
boundary for nearest rounding. At the critical level it is a cell center,
and all the target prices give exactly the same reading.
-/

namespace Rati.LogicalInduction.Branching.Display.Reading

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S T : ℕ → R} {D : Rule R} {F : (ℕ → R) → Path} {P : Market Unit R}
  {x y : Path} {L i j n : ℕ} {w : R} {δ : ℕ → R} {a : ℕ → ℕ} {s : Set ℕ}
  {M : ℕ → R → R}

variable [Archimedean R]

/-- Every date after the first is either informative or hides the target.
Only the informative dates have to be available arbitrarily late. -/
theorem wins_iff {A : ℕ → Prop} (read : ∀ i, 0 < i → A i → Reads M i)
    (blind : ∀ i, 0 < i → ¬ A i → Blind M i) :
    Wins M ↔ ∀ n, ∃ i ≥ n, A i := by
  constructor
  · intro win
    by_contra! late
    obtain ⟨m, h⟩ := late
    exact (hides_of_eventually (M := M)
      ⟨m+1, fun i hi => blind i (by omega) (h i (by omega))⟩).no_win win
  intro often
  apply wins_of_often
  intro n
  obtain ⟨i, hi, ok⟩ := often (n+1)
  exact ⟨i, by omega, read i (by omega) ok⟩

variable [FloorRing R]

/-- Exact cutoff for truncation. -/
theorem down_iff (k : ℕ → ℕ) :
    Wins (down (R := R) k) ↔ ∀ n, ∃ i ≥ n, 2 * i ≤ k i :=
  wins_iff (fun _ hi => down_reads hi) (fun _ hi h => down_blind hi (lt_of_not_ge h))

/-- Exact cutoff for rounding to nearest, ties upward. -/
theorem nearest_iff (k : ℕ → ℕ) :
    Wins (nearest (R := R) k) ↔ ∀ n, ∃ i ≥ n, k i = 2 * i - 1 ∨ 2 * i < k i :=
  wins_iff (fun _ hi => nearest_reads hi) (fun _ hi h => nearest_blind hi (by omega))

/-- Nearest rounding can erase information when a bit is added.
One more bit restores sufficient resolution. -/
theorem extra_bit (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] [FloorRing R] :
    Wins (nearest (R := R) (fun i => 2 * i - 1)) ∧
    Hides (nearest (R := R) (fun i => 2 * i)) ∧
    Wins (nearest (R := R) (fun i => 2 * i + 1)) ∧
    Wins (down (R := R) (fun i => 2 * i)) ∧
    Hides (down (R := R) (fun i => 2 * i - 1)) := by
  refine ⟨(nearest_iff _).mpr (fun n => ⟨n, le_rfl, Or.inl rfl⟩),
    hides_of_eventually ⟨1, fun i hi => nearest_blind hi (Or.inr rfl)⟩,
    (nearest_iff _).mpr (fun n => ⟨n, le_rfl, Or.inr (Nat.lt_succ_self _)⟩),
    (down_iff _).mpr (fun n => ⟨n, le_rfl, le_rfl⟩),
    hides_of_eventually ⟨1, fun i hi => down_blind hi ?_⟩⟩
  omega

end Rati.LogicalInduction.Branching.Display.Reading
