/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card

/-!
# Saturation on a finite set

Run an inflationary step to a fixed point. Stop as soon as the next
step makes no change. Used for graph reachability and reconstruction.
-/

@[expose] public section

namespace Rati.Physics.Saturate

variable {X : Type} [Fintype X] [DecidableEq X] (grow : Finset X → Finset X)

/-- No change signals saturation. -/
def loop : ℕ → Finset X → Finset X
  | 0, s => s
  | k + 1, s =>
    let t := grow s
    if t = s then s else loop k t

def closure (seed : Finset X) := loop grow (Fintype.card X) seed

variable (extends_set : ∀ s, s ⊆ grow s)
include extends_set

omit [Fintype X] in
private theorem contains (k) (s : Finset X) : s ⊆ loop grow k s := by
  induction k generalizing s with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    rw [loop]
    split
    · exact Finset.Subset.refl _
    · exact (extends_set _).trans (ih _)

theorem starts (seed : Finset X) : seed ⊆ closure grow seed :=
  contains grow extends_set _ _

private theorem fixed (k) (s : Finset X) (fuel : Fintype.card X ≤ k + s.card) :
    grow (loop grow k s) = loop grow k s := by
  have more (u : Finset X) (ne : grow u ≠ u) :
      u.card < (grow u).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨extends_set _, Ne.symm ne⟩)
  induction k generalizing s with
  | zero =>
    rw [loop]
    by_contra ne
    have := more s ne
    have := Finset.card_le_univ (grow s)
    omega
  | succ k ih =>
    rw [loop]
    split
    · assumption
    · rename_i ne
      exact ih _ (by have := more s ne; omega)

theorem saturated (seed : Finset X) :
    grow (closure grow seed) = closure grow seed :=
  fixed grow extends_set (Fintype.card X) seed (by omega)

omit extends_set in
theorem invariant (seed : Finset X) (P : X → Prop) (start : ∀ x ∈ seed, P x)
    (keep : ∀ s, (∀ x ∈ s, P x) → ∀ x ∈ grow s, P x) :
    ∀ x ∈ closure grow seed, P x := by
  suffices ∀ k, ∀ s, (∀ x ∈ s, P x) → ∀ x ∈ loop grow k s, P x from
    this _ seed start
  intro k
  induction k with
  | zero => exact fun _ ok => ok
  | succ k ih =>
    intro s ok
    rw [loop]
    split
    · exact ok
    · exact ih _ (keep _ ok)

end Rati.Physics.Saturate
