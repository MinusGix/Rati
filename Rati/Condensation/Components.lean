/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.CommonPart
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! # Reachability by finite expansion on the observation table -/

@[expose] public section
namespace Rati.Condensation

variable {I E : Type} [Fintype E] [DecidableEq E] {X : I → Type} [∀ i, DecidableEq (X i)]
    (obs : (i : I) → E → X i) (A : Finset I)

/-- Add all neighbours of the current set. -/
def expand (S : Finset E) : Finset E :=
  S ∪ Finset.univ.filter fun y => ∃ x ∈ S, ∃ i ∈ A, obs i x = obs i y

theorem mem_expand {S : Finset E} {y : E} :
    y ∈ expand obs A S ↔ y ∈ S ∨ ∃ x ∈ S, Edge obs A x y := by simp [expand, Edge]

def flood (x : E) : ℕ → Finset E
  | 0 => {x}
  | n + 1 => expand obs A (flood x n)

theorem flood_mono (x : E) (n : ℕ) : flood obs A x n ⊆ flood obs A x (n + 1) :=
  fun _ hy => (mem_expand obs A).mpr (.inl hy)

theorem flood_fixed (x : E) :
    expand obs A (flood obs A x (Fintype.card E)) = flood obs A x (Fintype.card E) := by
  have grow (n : ℕ) : flood obs A x (n + 1) = flood obs A x n ∨
      n < (flood obs A x n).card := by
    induction n with
    | zero => right; simp [flood]
    | succ n ih =>
      rcases ih with he | hlt
      · exact .inl (congrArg (expand obs A) he)
      · by_cases eq : flood obs A x (n + 1) ⊆ flood obs A x n
        · exact .inl (congrArg (expand obs A)
            (Finset.Subset.antisymm eq (flood_mono obs A x n)))
        · exact .inr (lt_of_le_of_lt hlt (Finset.card_lt_card ⟨flood_mono obs A x n, eq⟩))
  exact (grow _).resolve_right (not_lt_of_ge (Finset.card_le_univ _))

/-- Executable representation of the canonical slot. -/
def component (x : E) := flood obs A x (Fintype.card E)

theorem mem_component (x y : E) : y ∈ component obs A x ↔ Linked obs A x y := by
  constructor
  · suffices ∀ n, ∀ v ∈ flood obs A x n, Linked obs A x v from this _ _
    intro n
    induction n with
    | zero =>
      intro v hv
      obtain rfl := Finset.mem_singleton.mp hv
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro v hv
      rcases (mem_expand obs A).mp hv with hv | ⟨u, hu, step⟩
      · exact ih _ hv
      · exact Relation.ReflTransGen.tail (ih _ hu) step
  · intro path
    unfold Linked at path
    induction path with
    | refl =>
      have self (n) : x ∈ flood obs A x n := by
        induction n with
        | zero => simp [flood]
        | succ n ih => exact flood_mono obs A x n ih
      exact self _
    | tail _ step ih =>
      unfold component
      rw [← flood_fixed obs A x]
      exact (mem_expand obs A).mpr (.inr ⟨_, ih, step⟩)

theorem component_eq (x y : E) :
    component obs A x = component obs A y ↔ part obs A x = part obs A y := by
  rw [Finset.ext_iff, Set.ext_iff]
  simp only [mem_component, part, Set.mem_ofPred_eq]

end Rati.Condensation
