/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactQuoteSignalEscape
import Rati.LogicalInduction.CompactQuoteSignalChains

/-!
# What the price of an untradable claim can reveal
-/

namespace LogicalLawsExamples

open Rati.LogicalInduction

open Compact Announcement

example {Φ World : Type*} {s : Set World} {v : World → Φ → ℚ}
    (rigid : Laws.Rigid s v) (A : Set (Φ → ℚ)) :
    Panel.Joint (.const s) v (fun _ => A) ↔ Laws.Rapid s v A :=
  (Laws.stationary rigid).trans Laws.prices_iff

open Signal

example : Panel.Joint worlds pay (fun _ => separate) ∧
    ¬ Panel.Individual worlds pay (fun _ => linked) :=
  ⟨free_joint, no_link⟩

example : Chain.OpenLoop worlds pay (fun _ => linked) ∧
    Chain.ScreenTest worlds pay (fun _ => linked) ∧
    ¬ Chain.Screenable Set.univ pay linked :=
  ⟨fixed_safe, screened, unbounded_signal⟩

example : Panel.Joint worlds pay (fun _ => escape) ∧
    (∀ p ∈ Game.numeric escape, p false ≠ 0) :=
  ⟨safe, fun _ h => no_limit h⟩

example (A : Set (Bool → ℚ)) (subA : A ⊆ separate) :
    Panel.Joint worlds pay (fun _ => A) ↔
      ∀ k : ℕ, ∀ ε : ℚ, 0 < ε → ∃ p ∈ A, p false * p true ^ k ≤ ε :=
  rate_iff subA

end LogicalLawsExamples
