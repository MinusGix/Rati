/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactLanguagePolicy

/-!
# Dictionary readings for adaptive policies

The public prices and payoffs here are exactly the dictionary
readings of the unrestricted theory. The stronger statement about
translating policies needs an actual compilation of the expression
language. Naming any collection of finite portfolios, even an
uncountable one, preserves protection against any countable
enumeration supplied before choosing the base prices.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Language

open Universal Adaptive

variable {Φ Ψ World C V : Type*}
  {W : WorldStream World} {eval : World → Φ → ℚ} {v : World → Ψ → ℚ}
  {D : ℕ → Φ → Set ℚ} {E : ℕ → Ψ → Set ℚ}
  {n : ℕ} {w : World} {P : Market Φ ℚ}
  {k : ℚ}

noncomputable def positions (b : Portfolio Φ ℚ) : Legs Φ :=
  b.support.toList.map fun j => (j, b j)

theorem amount_positions (b : Portfolio Φ ℚ) (p : Φ → ℚ) : amount p (positions b) = value p b := by
  classical
  have eq (l : List Φ) : amount p (l.map (fun j => (j, b j))) =
      (l.map (fun j => b j * p j)).sum := by
    induction l <;> simp [amount, *]
  rw [positions, eq, ← List.sum_toFinset _ b.support.nodup_toList, Finset.toList_toFinset]
  rfl

variable (books : Ψ → Portfolio Φ ℚ)

noncomputable def dictionary : Recipe Φ Ψ where
  cash _ _ := 0
  legs _ j := positions (books j)

theorem quote_dictionary (P : Market Φ ℚ) :
    (dictionary books).market P = Dictionary.read P books := by
  funext n j
  simp [Recipe.market, Recipe.row, dictionary, amount_positions, Dictionary.read]

theorem dictionary_realizes :
    (dictionary books).Realizes W eval (Dictionary.payoff eval books) := by
  intro n w _ j
  simp [Recipe.row, dictionary, amount_positions, Dictionary.payoff]

/-- A whole market of derived portfolios can be made available
alongside the original claims. -/
theorem publish_dictionary (can : Uniform.Selects C V W eval D)
    {e : (C → V) → ℕ → Policy Ψ} (visible : Uniform.Described e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Risk.Fits D (P u)) ∧ ∀ u, Protects W (Dictionary.payoff eval books)
        (fun k => (e u k).toTrader) (Dictionary.read (P u) books) := by
  simpa only [quote_dictionary] using Recipe.publish (dictionary_realizes books) can visible

/-- Keep every original claim by using its singleton portfolio. -/
noncomputable def expanded : Φ ⊕ Ψ → Portfolio Φ ℚ := Sum.elim (fun i => Finsupp.single i 1) books

theorem expanded_old (P : Market Φ ℚ) (i : Φ) :
    Dictionary.read P (expanded books) n (.inl i) = P n i := by
  simp [Dictionary.read, expanded]

theorem expanded_new (P : Market Φ ℚ) (j : Ψ) :
    Dictionary.read P (expanded books) n (.inr j) = value (P n) (books j) := rfl

theorem expanded_safe (can : Uniform.Selects C V W eval D)
    {e : (C → V) → ℕ → Policy (Φ ⊕ Ψ)} (visible : Uniform.Described e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Risk.Fits D (P u)) ∧ ∀ u, Protects W (Dictionary.payoff eval (expanded books))
        (fun k => (e u k).toTrader) (Dictionary.read (P u) (expanded books)) :=
  publish_dictionary (expanded books) can visible

end Language

end Rati.LogicalInduction.Compact
