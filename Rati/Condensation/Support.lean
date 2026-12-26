/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.CommonPart

/-!
# When can common records be spliced?

Eisenstat's ordered Markov property implies a support condition in the discrete
case. This file isolates a weaker requirement, involving only a singleton and
a cone at each step. It does not assume or conclude probabilistic independence.
-/

@[expose] public section

namespace Rati.Condensation

variable {I E : Type} [DecidableEq I] {X : I → Type} {L : Finset I → Type}
  (obs : (i : I) → E → X i) (C : (A : Finset I) → E → L A)

/-- C A models the tuple of all latents whose contribution sets contain A. -/
structure Shared : Prop where
  read : ∀ A, ∀ i ∈ A, Function.FactorsThrough (C A) (obs i)
  decode : ∀ i, Function.FactorsThrough (obs i) (C {i})
  /-- Agreement on the overlap allows combining one view with the other bundle. -/
  splice : ∀ (A : Finset I), A.Nonempty → ∀ i, ∀ x y, C (insert i A) x = C (insert i A) y →
    ∃ z, obs i x = obs i z ∧ C A z = C A y

variable {obs C}

/-- Recombination forces the candidate to retain *every* common function. -/
theorem Shared.universal (h : Shared obs C) {A : Finset I} (ha : A.Nonempty)
    {M : Type} (f : E → M) :
    Function.FactorsThrough f (C A) ↔ ∀ i ∈ A, Function.FactorsThrough f (obs i) := by
  constructor
  · exact fun hf i hi _ _ he => hf (h.read A i hi he)
  · induction A using Finset.induction_on with
    | empty => exact (ha.ne_empty rfl).elim
    | @insert i A _ ih =>
      intro hf x y he
      have hi := hf i (Finset.mem_insert_self i A)
      by_cases hn : A.Nonempty
      · obtain ⟨z, hx, hy⟩ := h.splice A hn i x y he
        exact (hi hx).trans (ih hn (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hy)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn] at he
        exact hi (h.decode i he)

/-- Support version of the mutual determination in Corollary 5.16. -/
theorem Shared.correspondence {L' : Finset I → Type} {C' : (A : Finset I) → E → L' A}
    (h : Shared obs C) (h' : Shared obs C') {A : Finset I} (ha : A.Nonempty) :
    Function.FactorsThrough (C A) (C' A) ∧ Function.FactorsThrough (C' A) (C A) :=
  ⟨(h'.universal ha _).mpr (h.read A), (h.universal ha _).mpr (h'.read A)⟩

theorem Shared.cells (h : Shared obs C) {A : Finset I} (ha : A.Nonempty) (x y : E) :
    C A x = C A y ↔ Linked obs A x y := by
  rw [← part_eq_iff]
  exact ⟨fun he => (h.universal ha _).mpr (fun _ hi => visible obs A hi) he,
    fun he => (Condensation.universal obs A _).mpr (h.read A) he⟩

/-- A test on the observation table alone, with no latent alphabets to search. -/
def Splices (obs : (i : I) → E → X i) : Prop :=
  ∀ A : Finset I, A.Nonempty → ∀ i x y, Linked obs (insert i A) x y →
    ∃ z, obs i x = obs i z ∧ Linked obs A z y

theorem Shared.splices (h : Shared obs C) : Splices obs := by
  intro A ha i x y p
  obtain ⟨z, hx, hy⟩ := h.splice A ha i x y ((h.cells (Finset.insert_nonempty i A) x y).mpr p)
  exact ⟨z, hx, (h.cells ha z y).mp hy⟩

/-- If any such system exists, the graph components themselves implement one. -/
theorem canonical (h : Splices obs) : Shared obs (part obs) where
  read A _ hi := visible obs A hi
  decode i := (universal obs {i} _).mpr (by
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact fun _ _ he => he)
  splice A ha i x y he := by
    obtain ⟨z, hx, hy⟩ := h A ha i x y ((part_eq_iff obs _ x y).mp he)
    exact ⟨z, hx, (part_eq_iff obs A z y).mpr hy⟩

/-- This decides existence at the level of support, without any probability weights. -/
theorem exists_shared_iff (obs : (i : I) → E → X i) :
    (∃ (K : Finset I → Type) (D : (A : Finset I) → E → K A), Shared obs D) ↔ Splices obs :=
  ⟨by rintro ⟨_, _, h⟩; exact h.splices, fun h => ⟨_, _, canonical h⟩⟩

end Rati.Condensation
