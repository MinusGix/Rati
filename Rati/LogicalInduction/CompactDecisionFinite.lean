/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactDecisionFixed
import Rati.LogicalInduction.CompactRiskFinite

/-!
# Exactly when a finite palette suffices

With a finite menu fixed across dates and claims, individual
eventual decisions are too weak. A common deadline must exist,
and the palette must include every answer used by the language.
Negation and closure under other connectives are unnecessary.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Decision

open Risk (Classifies Priceable Full Model Viable RepeatedTest)
open Language.Endpoint (adjust)

variable {Φ World C V : Type*} {W : WorldStream World}
  {truth : World → Φ → Bool} {answer : Φ → Bool} {D : ℕ → Φ → Set ℚ}
  {A : Set ℚ} {b : Bool} {n : ℕ} {j : Φ}

def SettledBy (W : WorldStream World) (truth : World → Φ → Bool) (answer : Φ → Bool) :=
  ∃ n, ∀ w ∈ W.atDay n, ∀ j, truth w j = answer j

theorem settled_iff : SettledBy W truth answer ↔ ∀ b, ¬ Frontier W truth answer b := by
  constructor
  · rintro ⟨n, same⟩ b fresh
    obtain ⟨j, _, w, hw, ne⟩ := fresh n
    exact ne (same w hw j)
  intro ends
  unfold Frontier at ends
  push Not at ends
  choose t fixed using ends
  refine ⟨max (t false) (t true), fun w hw j => ?_⟩
  have early : t (answer j) ≤ max (t false) (t true) := by
    cases answer j
    · exact le_max_left ..
    exact le_max_right ..
  exact fixed (answer j) j rfl w (W.anti early hw)

theorem no_interval (finite : A.Finite) : ¬ Band.NearOne A := by
  rintro ⟨c, pos, _, room⟩
  exact Risk.Thin.of_finite finite 0 c pos room

theorem finite_iff (finite : A.Finite) :
    Palette W truth answer A ↔ (∀ j, bit (answer j) ∈ A) ∧ SettledBy W truth answer := by
  constructor
  · rintro ⟨close, openNow⟩
    refine ⟨fun j => ?_, settled_iff.mpr fun b fresh =>
      no_interval (finite.image _) (openNow b fresh)⟩
    obtain ⟨p, fit, one⟩ := (Risk.close_finite (finite.image _)).mp (close j)
    have same : p = bit (answer j) := by
      cases eq : answer j <;> simp [orient, bit, eq] at one ⊢ <;> linarith
    rwa [← same]
  rintro ⟨fits, settled⟩
  refine ⟨fun j ε ep => ⟨1, ⟨_, fits j, ?_⟩, by simpa using ep.le⟩,
    fun b fresh => (settled_iff.mp settled b fresh).elim⟩
  cases answer j <;> simp [bit, orient]

theorem finite [Nonempty (C → V)] (done : Decides W truth answer)
    (live : ∀ n, (W.atDay n).Nonempty) (small : A.Finite) :
    Classifies C V W (pay truth) (fun _ _ => A)
      ((∀ j, bit (answer j) ∈ A) ∧ SettledBy W truth answer) := by
  rw [← propext (finite_iff small)]
  exact fixed done live

end Decision

end Rati.LogicalInduction.Compact
