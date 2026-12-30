/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementMixtureSolvency
import Rati.LogicalInduction.CompactAnnouncementUnitProfiles
import Rati.LogicalInduction.CompactAnnouncementLanguageCore

/-!
# Tests of the entire credit schedule

Changing the class of payoffs changes the geometry of the answer.
The reduction to one day works even without bounds.
-/

namespace LogicalCashExamples

open Rati.LogicalInduction

open Compact Announcement

variable {Φ World : Type*} (W : WorldStream World) (v : World → Φ → ℚ)
  (D : ℕ → Set (Φ → ℚ)) (n : ℕ)

example : Mixtures.AlmostOne W v D n ↔ ∀ i ≥ n, Mixtures.FirstDay W v D i :=
  Mixtures.future_iff

example : Mixtures.AlmostOne W v D n ↔ ∀ i ≥ n, Mixtures.OnMenu (W.atDay i) v (D i) :=
  Mixtures.local_iff

example (bounded : Panel.Bounded (W.atDay n) v) :
    Mixtures.AlmostOne W v D n ↔ ∀ i ≥ n, Mixtures.Complete (W.atDay i) v (D i) :=
  Mixtures.almost_iff bounded

example : (¬ Wins W v D n (1, 0)) ↔ ∀ i ≥ n, UnitStake.Exact (W.atDay i) v (D i) :=
  UnitStake.unit_iff

example (unit : ∀ w ∈ W.atDay n, v w ∈ box Φ) :
    (¬ Wins W v (fun _ => box Φ) n (1, 0)) ↔
      ∀ x ∈ W.atDay n, ∀ y ∈ W.atDay n, v x = v y :=
  UnitStake.box_iff unit

open Sublanguage

example : Panel.Joint W v D ↔ ∃ i c, UniformCredit W v D i c := finite_iff

example : Panel.Joint W v D ↔
    ∀ S : Set Φ, S.Countable → Panel.Joint W (pay S v) (menus S D) := countable_iff

example : ∃ U : Set Φ, U.Countable ∧ ∀ S ⊇ U, SameCredit W v D S := countable_core W v D

end LogicalCashExamples
