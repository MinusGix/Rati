/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameSwitch

/-!
# Compiling an arbitrary winning tree into a causal trader

A single row selection lemma captures the observation restriction.
The compiler can therefore use a different branch for every price
row, provided that branch can be selected with the allowed access.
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

variable {z u : Strategy Φ} {mode : View Φ} {A : Set (Φ → ℚ)} {b : Gamble Φ ℚ}

def Valid (A : Set (Φ → ℚ)) (a : Gamble Φ ℚ) (good : Gamble Φ ℚ → Prop)
    (p : Φ → ℚ) : Option {b // good b} → Prop
  | none => p ∉ A
  | some b => value b.1 p < value a p

def CanPick (mode : View Φ) (A : Set (Φ → ℚ)) :=
  ∀ (a : Gamble Φ ℚ) (good : Gamble Φ ℚ → Prop),
    (∀ p ∈ A, ∃ b, good b ∧ value b p < value a p) →
    ∃ pick : (Φ → ℚ) → Option {b // good b}, Chooses mode pick ∧
      ∀ p, Valid A a good p (pick p)

theorem can_pick (A : Set (Φ → ℚ)) : CanPick .full A := by
  intro a good next
  have each (p) : ∃ k, Valid A a good p k := by
    by_cases fit : p ∈ A
    · obtain ⟨b, hb, cheap⟩ := next p fit
      exact ⟨some ⟨b, hb⟩, cheap⟩
    exact ⟨none, fit⟩
  choose pick ok using each
  exact ⟨pick, ⟨False.elim, fun _ _ lim => lim.1.elim⟩, ok⟩

theorem Wins.observe (h : Wins W eval D n a)
    (access : ∀ i ≥ n, CanPick mode (D i)) (sol : Solvent W eval n a) :
    Covers mode W eval D n n a (fun _ => True) := by
  apply h (fun i x => n ≤ i → Solvent W eval i x →
    Covers mode W eval D i i x (fun _ => True)) _ le_rfl sol
  intro i x turn late ok
  let good (b : Gamble Φ ℚ) := Solvent W eval i b ∧
    (High W eval i b ∨ Covers mode W eval D (i + 1) (i + 1) b (fun _ => True))
  have offer (p) (hp : p ∈ D i) : ∃ b, good b ∧ value b p < value x p := by
    obtain ⟨b, safe, cheap, win⟩ := turn p hp
    exact ⟨b, ⟨safe, win.imp_right fun r =>
      r (Nat.le_succ_of_le late) (safe.later (Nat.le_succ _))⟩, cheap⟩
  obtain ⟨pick, read, valid⟩ := access i late x good offer
  have per (k) : Covers mode W eval D i i x (fun p => Valid (D i) x good p k) := by
    cases k with
    | none =>
      refine ⟨_, Legal.zero, fun _ _ _ => rfl, fun _ _ t ht w hw => ?_, fun P fit no =>
        (no (fit i)).elim⟩
      simpa [capital, worldProfit, dayProfit] using ok.later ht w hw
    | some b => exact trade x b.2.1 b.2.2
  unfold Covers at per
  choose plan run idle low high using per
  obtain ⟨legal, off⟩ := branch read run idle
  exact ⟨_, legal, off, fun P _ => low _ P (valid _), fun P fit _ => high _ P fit (valid _)⟩

end Game

end Rati.LogicalInduction.Compact
