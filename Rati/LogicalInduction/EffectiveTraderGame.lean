/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderDiagonal

/-!
# A trading game on the moving bit frontier

Histories list past discounts with the most recent first. At the next
round the rule sees the new discount before choosing its quantity.
Capital records the all-true continuation. The other settlement is a
possible witness to profit or ruin in this round only.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

/-- Previous discounts, current discount, and the signed number of shares. -/
abbrev Rule := List ℚ → ℚ → ℚ

/-- Initial capital plus cumulative profit on the all-true world. -/
def capital (b : ℚ) (f : Rule) : List ℚ → ℚ
  | [] => b
  | d :: s => capital b f s + f s d * d

/-- Capital when only the most recent bit pays zero. -/
def branch (b : ℚ) (f : Rule) (s : List ℚ) (d : ℚ) : ℚ :=
  capital b f (d :: s) - f s d

/-- Each discount corresponds to a quote in the unit interval. -/
def Valid (s : List ℚ) : Prop := ∀ d ∈ s, 0 ≤ d ∧ d ≤ 1

/-- Every possible settlement so far lies strictly below the target,
including the opening balance before any trades. -/
def Below (b : ℚ) (f : Rule) (H : ℚ) : List ℚ → Prop
  | [] => b < H
  | d :: s => Below b f H s ∧ capital b f (d :: s) < H ∧ branch b f s d < H

/-- Both settlements remain nonnegative after every valid history. -/
def Solvent (b : ℚ) (f : Rule) : Prop :=
  0 ≤ b ∧ ∀ s : List ℚ, Valid s → ∀ d : ℚ, 0 ≤ d → d ≤ 1 →
    0 ≤ capital b f (d :: s) ∧ 0 ≤ branch b f s d

/-- Every valid history of the given length contains a settlement at
or above the target. -/
def Forces (b : ℚ) (f : Rule) (H : ℚ) (N : ℕ) : Prop :=
  ∀ s : List ℚ, Valid s → s.length = N → ¬ Below b f H s

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
