/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSchedules

/-!
# Deciding a uniform guarantee directly from the primitive edits

Use one minimum blind preparation. A goal-independent sensor diagnostic
then suffices. On its classes we only need to test the zero residue.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A O : Type} [Fintype X] [DecidableEq X] (E : EditAction X A)
  (alphabet : List A) (all : ∀ a, a ∈ alphabet)

/-- Prepare an arbitrary minimum image, once for all subsequent tasks. -/
def minimumWord : List A :=
  ((E.representatives alphabet).argmin (fun w => (E.remaining w).card)).getD []

include all in
theorem minimumWord_spec : E.Minimum (E.minimumWord alphabet) := by
  unfold minimumWord
  cases eq : (E.representatives alphabet).argmin (fun w => (E.remaining w).card) with
  | none =>
    obtain ⟨u, hu, _⟩ := E.representative alphabet all []
    rw [List.argmin_eq_none.mp eq] at hu
    contradiction
  | some u =>
    intro v
    obtain ⟨w, hw, _, hit⟩ := E.representative alphabet all v
    have le : (E.remaining u).card ≤ (E.remaining w).card :=
      List.le_of_mem_argmin (f := fun w => (E.remaining w).card) hw (Option.mem_def.mpr eq)
    rw [hit] at le
    change (E.image u).encard ≤ (E.image v).encard
    simpa only [← E.coe_remaining, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] using le

variable [DecidableEq O] (sense : X → O) (G : X → Bool)

/-- Decide one uniform guarantee from a completely unknown physical start.
There is no requirement that the whole state space be restorable. -/
def checkGuarantee :=
  let B := E.remaining (E.minimumWord alphabet)
  acceptsPhase (E.schedules alphabet (fun _ => G) sense B) 0

variable [Nonempty A]
include all

theorem checkGuarantee_iff :
    E.checkGuarantee alphabet sense G = true ↔ (E.adaptive sense).Can {x | G x} := by
  let B := E.remaining (E.minimumWord alphabet)
  have best : E.MinimalImage ↑B :=
    (E.minimal_iff_minimum _).mpr ⟨_, E.minimumWord_spec alphabet all, (E.coe_remaining _).symm⟩
  let b : E.Mark := ⟨_, best⟩
  have ready : E.Restorable ↑B := (E.restorable_iff _).mpr ⟨b, Set.Subset.rfl⟩
  rw [adaptive_iff_period E sense b]
  exact E.acceptsPhase_iff alphabet all (fun _ => G) sense B ready 0

theorem checkGuarantee_circuit_iff :
    E.checkGuarantee alphabet sense G = true ↔
      ∃ n, ∃ (M : Type) (C : Embedded.Circuit M O A), ∀ x,
        G (Embedded.atTime (E.feedback sense) C x n).plant := by
  rw [E.checkGuarantee_iff alphabet all, adaptive_circuit_iff]
  rfl

end Rati.Physics.EditAction
