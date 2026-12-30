/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchDelay

/-!
# Precision that varies with the date

The whole schedule of error guarantees is fixed before play. A positive
shortfall from the critical error buys a small gain after sufficiently
many steps. We count shortfalls only on dates spaced in proportion to the
waiting time. The constants allow a selected schedule to be thinned by a
fixed factor without changing whether total gain is bounded.
-/

namespace Rati.LogicalInduction.Branching.Display

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S T : ℕ → R} {D : Rule R} {F : (ℕ → R) → Path} {P : Market Unit R}
  {x y : Path} {L i j n : ℕ} {w : R} {δ : ℕ → R} {a : ℕ → ℕ} {s : Set ℕ}

/-- How far below the critical error the display is on day `i`,
in units of that day's radius. -/
def gap (δ : ℕ → R) (i : ℕ) := max 0 (2/3 - δ i)

omit [IsStrictOrderedRing R] in
theorem gap_nonneg (δ : ℕ → R) (i : ℕ) : 0 ≤ gap δ i := le_max_left ..

omit [IsStrictOrderedRing R] in
theorem gap_eq (pos : 0 < gap δ i) : gap δ i = 2/3 - δ i :=
  max_eq_right (le_of_not_gt fun h => pos.ne' (max_eq_left h.le))

def Matches (δ S : ℕ → R) (P : Market Unit R) : Prop :=
  ∀ i, |P i () - S i| ≤ δ i * radius R i

/-- A single causal pair must succeed on every compatible tape and
market, given the public schedule of error tolerances. -/
def ForcesAt (δ : ℕ → R) : Prop :=
  (∀ i, 0 ≤ δ i) ∧ ∃ (F : (ℕ → R) → Path) (H : (ℕ → R) → Trader Unit R),
    Causal F ∧ Causal H ∧ ∀ S P, Matches δ S P →
      ExploitsStream (stream R (F S)) payoff P (H S)

/-- Each selected date must have a gap large enough relative to
the radius at the next selected date. -/
def Separated (δ : ℕ → R) (s : Set ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → (1/3 : R) * (1/4 : R)^(j-i) < gap δ i

/-- Total mass on a set up to an exclusive horizon. -/
noncomputable def mass (s : Set ℕ) (g : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, s.indicator g i

def Costed (s : Set ℕ) (g : ℕ → R) : Prop :=
  ∃ B, ∀ n, mass s g n ≤ B

/-- Bounded totals for each admissible selection. No common bound on
different selections is assumed. -/
def FiniteGaps (δ : ℕ → R) : Prop :=
  ∀ s, Separated δ s → Costed s (gap δ)

/-- Consecutive trading dates leave enough time for at least half
the gap to become a guaranteed profit. -/
def Schedule (δ : ℕ → R) (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧
    (∀ k, (5/3 : R)*(1/4 : R)^(a (k+1) - a k) ≤ gap δ (a k) / 2) ∧
    ∀ B, ∃ n, B < ∑ k ∈ Finset.range n, gap δ (a k)

end Rati.LogicalInduction.Branching.Display
