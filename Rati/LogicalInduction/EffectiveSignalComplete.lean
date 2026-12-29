/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveDialogueCriterion
import Rati.LogicalInduction.EffectiveDialogueProtocol
import Rati.LogicalInduction.EffectiveMoving

/-!
# Retaining the core properties under richer observation rules

Register the original witnesses and a countable set of ordinary
traders as procedures which ignore the signal. This works with either
a full signal or a promise on termination.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Adaptive Reader

variable {σ ι Φ World : Type*} {signal : ℚ → σ} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {test : ι → ℚ → Bool} {A : Set (ι → Bool)} {B : Set (Trader Φ ℚ)}

theorem Reader.protects_iff (ends : Signal.Endpoints W eval claim)
    (proof : Reader.Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Reader.Protects W eval test claim ↔
      Reader.Room test ∨ ∃ m, ∀ n ≥ m, ∀ w ∈ W.atDay n, eval w (claim n) = 1 := by
  rw [← Dialogue.univ_iff, Dialogue.protects_iff (Set.subset_univ _)
    Dialogue.subcover_univ ends proof unit live, Dialogue.centers_univ_iff]

private theorem complete_of_closed [Countable Φ] {s : ℕ → ℚ → σ}
    (allowed : ((σ → Policy Φ) → Prop))
    (ignore : ∀ a : Policy Φ, allowed (fun _ => a))
    (can : ∀ C : Set (σ → Policy Φ), C.Countable → (∀ r ∈ C, allowed r) →
      ∃ P : Market Φ ℚ, UnitPrices P ∧ IsLogicalInductorStream W eval
        ((fun r => Moving.execute s claim r P) '' C) P)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) (fixed : B.Countable)
    {C : Set (σ → Policy Φ)} (count : C.Countable) (ok : ∀ r ∈ C, allowed r) :
    ∃ P : Market Φ ℚ, Complete.SatisfiesCompleteLIA W eval P ∧
      IsLogicalInductorStream W eval B P ∧ IsLogicalInductorStream W eval
        ((fun r => Moving.execute s claim r P) '' C) P := by
  obtain ⟨e, cover⟩ := (Complete.completeEfficiencyClass (Φ := Φ)).countable_cover
  let a := fun k (_ : σ) => Policy.ofStrategy (e k)
  let b := fun (T : Trader Φ ℚ) (_ : σ) => fixedPolicy T
  have all := ((Set.countable_range a).union (fixed.image b)).union count
  obtain ⟨P, prices, safe⟩ := can _ all (by
    rintro _ ((⟨k, rfl⟩ | ⟨T, _, rfl⟩) | mem)
    · exact ignore _
    · exact ignore _
    exact ok _ mem)
  refine ⟨P, Complete.satisfiesCompleteLIA_of_isLI live unit prices ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨k, rfl⟩ := cover s hs
    exact safe _ ⟨a k, .inl (.inl ⟨k, rfl⟩), rfl⟩
  · intro T mem
    refine safe _ ⟨b T, .inl (.inr ⟨T, mem, rfl⟩), ?_⟩
    funext n
    simp [b, Moving.execute]
  rintro _ ⟨f, hf, rfl⟩
  exact safe _ ⟨f, .inr hf, rfl⟩

theorem Moving.Protects.complete [Countable Φ] {s : ℕ → ℚ → σ}
    (can : Moving.Protects W eval s claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) (fixed : B.Countable)
    {C : Set (σ → Policy Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, Complete.SatisfiesCompleteLIA W eval P ∧
      IsLogicalInductorStream W eval B P ∧ IsLogicalInductorStream W eval
        ((fun r => Moving.execute s claim r P) '' C) P :=
  complete_of_closed (s := s) (fun _ => True) (fun _ => trivial)
    (fun D h _ => can D h) unit live fixed count (fun _ _ => trivial)

theorem Signal.Protects.complete [Countable Φ] (can : Signal.Protects W eval signal claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) (fixed : B.Countable)
    {C : Set (σ → Policy Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, Complete.SatisfiesCompleteLIA W eval P ∧
      IsLogicalInductorStream W eval B P ∧ IsLogicalInductorStream W eval
        ((fun r => Signal.execute signal claim r P) '' C) P :=
  complete_of_closed (s := fun _ => signal) (fun _ => True) (fun _ => trivial)
    (fun D h _ => can D h) unit live fixed count (fun _ _ => trivial)

theorem Dialogue.Protects.complete [Countable Φ]
    (can : Dialogue.Protects W eval test claim A)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) (fixed : B.Countable)
    {C : Set ((ι → Bool) → Policy Φ)} (count : C.Countable)
    (ok : ∀ r ∈ C, Dialogue.Finishes A r) :
    ∃ P : Market Φ ℚ, Complete.SatisfiesCompleteLIA W eval P ∧
      IsLogicalInductorStream W eval B P ∧ IsLogicalInductorStream W eval
        ((fun r => Signal.execute (Reader.answers test) claim r P) '' C) P :=
  complete_of_closed (s := fun _ => Reader.answers test) (Dialogue.Finishes A)
    Dialogue.finishes_const can unit live fixed count ok

end Rati.LogicalInduction.Universal.Effective
