/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.DecisionMemory
public import Mathlib.Data.Fintype.Prod

/-!
# Executable diagnostics for finite decision tasks

Find acceptable actions for an information cell, or exhibit the hidden
contexts defeating each proposed action. Only reached cells are tested.
-/

@[expose] public section

namespace Rati.Physics.DecisionTask

variable {Q E O A M : Type}

section Check

variable (T : DecisionTask Q E O A) (store : E → M)
  [Fintype E] [DecidableEq O] [DecidableEq M]
  [∀ q e, DecidablePred (T.accepts q e)]

/-- Every context still compatible with this record that rejects a. -/
def against (m : M) (q : Q) (o : O) (a : A) : Finset E :=
  Finset.univ.filter fun e =>
    store e = m ∧ T.see.run q e = o ∧ ¬ T.accepts q e a

variable [Fintype A]

/-- All acceptable actions, including ties. -/
def options (m : M) (q : Q) (o : O) : Finset A :=
  Finset.univ.filter fun a => (T.against store m q o a).card = 0

theorem mem_options (m : M) (q : Q) (o : O) (a : A) :
    a ∈ T.options store m q o ↔
      ∀ e, store e = m → T.see.run q e = o → T.accepts q e a := by
  simp [options, against, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

variable [Fintype Q]

/-- A query and representative context for each failure. Repeated records
are harmless and no enumeration of all memory or observation values is needed. -/
def failures : Finset (Q × E) :=
  Finset.univ.filter fun (q, e) => (T.options store (store e) q (T.see.run q e)).card = 0

theorem works_iff [Nonempty A] :
    T.Works store ↔ T.failures store = ∅ := by
  classical
  rw [T.works_iff_cells, failures, Finset.filter_eq_empty_iff]
  constructor
  · rintro h ⟨q, e⟩ _ empty
    obtain ⟨a, ok⟩ := h (store e) q (T.see.run q e)
    exact (Finset.card_pos.mpr ⟨a, (T.mem_options store _ _ _ _).mpr ok⟩).ne' empty
  · intro h m q o
    by_cases hit : ∃ e, store e = m ∧ T.see.run q e = o
    · obtain ⟨e, rfl, rfl⟩ := hit
      obtain ⟨a, ha⟩ := Finset.card_pos.mp
        (Nat.pos_of_ne_zero (@h (q, e) (Finset.mem_univ _)))
      exact ⟨a, (T.mem_options store _ _ _ _).mp ha⟩
    · exact ⟨Classical.arbitrary A, fun e hm ho => (hit ⟨e, hm, ho⟩).elim⟩

end Check

/-- Exact best response to a context. A policy can be any installation,
including an inspecting program. The environment need not optimize. -/
def bestResponse {R : Type*} [LE R] (see : Experiment Q E O)
    (pay : Q → E → A → R) : DecisionTask Q E O A :=
  ⟨see, fun q e a => ∀ b, pay q e b ≤ pay q e a⟩

instance {R : Type*} [LE R] [DecidableLE R] [Fintype A]
    (see : Experiment Q E O) (pay : Q → E → A → R) (q : Q) (e : E) :
    DecidablePred ((bestResponse see pay).accepts q e) :=
  fun _ => Fintype.decidableForallFintype

end Rati.Physics.DecisionTask
