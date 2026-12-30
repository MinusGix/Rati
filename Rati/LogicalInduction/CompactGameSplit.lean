/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameSplitFlexible

/-!
# Two separately harmless reports can recover every price

For a fixed menu sequence, split each exact quote into two natural
numbers. Either half alone leaves the numerical game unchanged
for every evidence stream. Together they determine the full quote.
Allow arbitrary links across coordinates and arbitrary rational
menus. Only the claim language is required to be countable.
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

namespace Split

open PairCode
open Reports
open Filter

variable {G : Set (Φ → ℚ)} {u : Ultrafilter (Φ → ℚ)} {F : Finset Φ}
  {tag : Cell Φ → Label}

theorem recovers (inj : Function.Injective tag) :
    ((part tag false).combine (part tag true)).Determines (quotes Φ) := by
  classical
  apply finite_report_iff.mpr
  intro r j
  refine ⟨{Sum.inl j, Sum.inr j}, ∅, 1, one_pos, fun q same _ => ?_⟩
  have left : tag (j, q j) false = tag (j, r j) false :=
    Sum.inl.inj (same (.inl j) (by simp))
  have right : tag (j, q j) true = tag (j, r j) true :=
    Sum.inr.inj (same (.inr j) (by simp))
  have eq : tag (j, q j) = tag (j, r j) := funext fun b => by
    cases b
    · exact left
    exact right
  exact congrArg Prod.snd (inj eq)

def Harmless (D : ℕ → Set (Φ → ℚ)) (R : Reports Φ Φ ℕ) :=
  R.rows D = (plain Φ).rows D

variable [Countable Φ]

theorem exists_code (D : ℕ → Set (Φ → ℚ)) :
    ∃ tag : Cell Φ → Label, Function.Injective tag ∧ ∀ b, Harmless D (part tag b) := by
  obtain ⟨tag, inj, realizes⟩ := codes (slice D)
  exact ⟨tag, inj, fun b => funext fun n => (preserves realizes n b).trans plain_closure.symm⟩

theorem Harmless.joint {R : Reports Φ Φ ℕ} (h : Harmless D R) :
    R.Joint W eval D ↔ (plain Φ).Joint W eval D := by
  rw [Reports.joint_iff, Reports.joint_iff, h]

theorem separate (D : ℕ → Set (Φ → ℚ)) :
    ∃ R B : Reports Φ Φ ℕ, Harmless D R ∧ Harmless D B ∧
      (R.combine B).Determines (quotes Φ) := by
  obtain ⟨_, inj, ok⟩ := exists_code D
  exact ⟨_, _, ok false, ok true, recovers inj⟩

theorem combined {R B : Reports Φ Φ ℕ}
    (both : (R.combine B).Determines (quotes Φ)) :
    (R.combine B).Joint W eval D ↔ Observers W eval D :=
  ⟨fun ok => quotes_iff.mp (both.joint ok),
    fun ok => (quotes_determine _).joint (quotes_iff.mpr ok)⟩

end Split

end Game

end Rati.LogicalInduction.Compact
