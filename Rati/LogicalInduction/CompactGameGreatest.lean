/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameSplit

/-!
# When is there a most informative safe language?

A language is greatest if it is safe and determines every separately
safe yes or no test. This already forces it to determine every safe
language. On countable claims it is equivalent to safety of reporting
every price exactly, together with determination of all those prices.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

open Filter

variable {I X : Type*} {A : Set (Φ → ℚ)} {u : Ultrafilter (Φ → ℚ)}

namespace Reports

variable {R : Reports Φ I X} {S : Finset (Fact Φ I X)} {x : Fact Φ I X}

open Split

variable {J Y : Type*} {B : Reports Φ J Y}

def Greatest (R : Reports Φ I X) (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) : Prop :=
  R.Joint W eval D ∧ ∀ test : Reports Φ Unit Bool, test.Joint W eval D → R.Determines test

theorem Greatest.determines (h : R.Greatest W eval D) (ok : B.Joint W eval D) :
    R.Determines B := by
  apply determines_iff_separated.mpr
  intro q j hit
  have reads := h.2 _ ((B.observes_bit q j).joint ok)
  exact B.bit_excludes q j (reads.subset _ hit)

variable [Countable Φ]

/-- Each of the two languages can be chosen to preserve all numerical
closures for this menu sequence, independently of the evidence. -/
theorem pair_iff :
    (∃ R B : Reports Φ Φ ℕ, R.Joint W eval D ∧ B.Joint W eval D ∧
      ¬ (R.combine B).Joint W eval D) ↔
    (plain Φ).Joint W eval D ∧ ¬ Observers W eval D := by
  constructor
  · rintro ⟨R, B, ok, _, bad⟩
    exact ⟨R.determines_plain.joint ok, fun exactPrices =>
      bad ((quotes_determine _).joint (quotes_iff.mpr exactPrices))⟩
  rintro ⟨ok, bad⟩
  obtain ⟨R, B, left, right, both⟩ := separate D
  exact ⟨R, B, left.joint.mpr ok, right.joint.mpr ok,
    fun safe => bad ((combined both).mp safe)⟩

theorem greatest_iff : R.Greatest W eval D ↔
    Observers W eval D ∧ R.Determines (quotes Φ) := by
  constructor
  · intro h
    have base := R.determines_plain.joint h.1
    obtain ⟨G, L, left, right, both⟩ := separate D
    have knows : R.Determines (G.combine L) :=
      combine_iff.mpr ⟨h.determines (left.joint.mpr base), h.determines (right.joint.mpr base)⟩
    exact ⟨(combined both).mp (knows.joint h.1), knows.trans both⟩
  rintro ⟨all, knows⟩
  exact ⟨(quotes_determine R).joint (quotes_iff.mpr all),
    fun test _ => knows.trans (quotes_determine test)⟩

theorem greatest_quotes : (quotes Φ).Greatest W eval D ↔ Observers W eval D :=
  greatest_iff.trans ⟨And.left, fun h => ⟨h, .refl _⟩⟩

theorem exists_greatest :
    (∃ R : Reports Φ Φ ℚ, R.Greatest W eval D) ↔ Observers W eval D :=
  ⟨fun ⟨_, h⟩ => (greatest_iff.mp h).1, fun h => ⟨_, greatest_quotes.mpr h⟩⟩

end Reports

end Game

end Rati.LogicalInduction.Compact
