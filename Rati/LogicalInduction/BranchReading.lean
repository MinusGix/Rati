/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchDisplay

/-!
# Which side of the midpoint is observable?

A fixed meter reads the transaction price each day. It may have very
asymmetric error. For a trade, only a mistake *against* the position
matters. A different obstruction arises when a whole central interval
always gives exactly the same report.
-/

namespace Rati.LogicalInduction.Branching.Display.Reading

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S T : ℕ → R} {D : Rule R} {F : (ℕ → R) → Path} {P : Market Unit R}
  {x y : Path} {L i j n : ℕ} {w : R} {δ : ℕ → R} {a : ℕ → ℕ} {s : Set ℕ}
  {M : ℕ → R → R}

/-- Every report bounds the price on the relevant side, to within half
a radius. No control on favorable errors is required. -/
def Reads (M : ℕ → R → R) (i : ℕ) : Prop :=
  ∀ (x : Path) (p : R), if M i p < center R x i
    then p ≤ center R x i + radius R i / 2
    else center R x i - radius R i / 2 ≤ p

/-- All possible ideal prices have a common reading. -/
def Blind (M : ℕ → R → R) (i : ℕ) : Prop :=
  ∀ (x : Path) (p : R), |p - center R x i| ≤ 2/3 * radius R i →
    M i p = M i (center R x i)

/-- The public tape for actual transaction prices. -/
def tape (M : ℕ → R → R) (P : Market Unit R) (i : ℕ) := M i (P i ())

/-- Causally force an exploit from the meter readings alone. -/
def Wins (M : ℕ → R → R) : Prop :=
  ∃ (F : (ℕ → R) → Path) (H : (ℕ → R) → Trader Unit R), Causal F ∧ Causal H ∧
    ∀ P, ExploitsStream (stream R (F (tape M P))) payoff P (H (tape M P))

/-- A common prefix-based tape with safe completions. -/
def Hides (M : ℕ → R → R) : Prop :=
  ∃ D : Rule R, Online D ∧ ∀ x, ∃ P, tape M P = D x ∧
    IsLogicalInductorStream (stream R x) payoff Set.univ P

theorem Hides.no_win (hide : Hides M) : ¬ Wins M := by
  rintro ⟨F, H, act, _, win⟩
  obtain ⟨D, obs, h⟩ := hide
  obtain ⟨x, hx, _⟩ := play obs act
  obtain ⟨P, eq, safe⟩ := h x
  have profit := win P
  rw [eq, ← hx] at profit
  exact safe _ trivial profit

end Rati.LogicalInduction.Branching.Display.Reading
