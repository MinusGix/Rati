/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMixedMarket
import Rati.LogicalInduction.EffectiveMixedBits
import Rati.LogicalInduction.EffectiveRelayAttack

/-!
# The exact test for separate digits and a trading calendar

For each earlier date i, its last listed copy is h i. Count i only
while that copy is still open, and only if both digit positions are
at least M. A uniform finite bound on this count for some M is both
necessary and sufficient. The converse uses two fixed policies trading
just the reference and one copy each.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Mixed

open Calendar Existence Adaptive Reader Finset

variable {h a b : ℕ → ℕ}

def BoundedOverlap (h a b : ℕ → ℕ) : Prop :=
  ∃ M K : ℕ, ∀ n,
    ((range n).filter fun i => n ≤ h i ∧ M ≤ a i ∧ M ≤ b i).card ≤ K

theorem bounded_iff : BoundedOverlap h a b ↔ ¬ Relay.Deep h a b := by
  unfold BoundedOverlap Relay.Deep
  push Not
  rfl

/-- Count just the dates at which both digits may be informative. -/
def effective (h a b : ℕ → ℕ) (M i : ℕ) :=
  if M ≤ a i ∧ M ≤ b i then h i else i

theorem prior_eq (h a b : ℕ → ℕ) (M n : ℕ) :
    prior (effective h a b M) n n =
      (range n).filter fun i => n ≤ h i ∧ M ≤ a i ∧ M ≤ b i := by
  ext i
  simp only [prior, mem_filter, mem_range]
  refine and_congr_right fun lt => ?_
  by_cases fine : M ≤ a i ∧ M ≤ b i
  · simp [effective, fine]
  simp [effective, lt.not_ge, fine]

theorem sufficient (today : ∀ n, n ≤ h n) (cap : BoundedOverlap h a b) : Protects h a b := by
  obtain ⟨M, K, bound⟩ := cap
  apply of_shallow (M := M) today
  intro l r left right
  have finite : Bounded (effective h a b M) K := fun n => by rw [prior_eq]; exact bound n
  apply market finite
  intro n
  unfold effective
  split
  · exact .inl rfl
  next low =>
    right
    by_cases lo : M ≤ a n
    · exact ⟨false, fun j => right j n (le_of_not_ge fun hi => low ⟨lo, hi⟩)⟩
    exact ⟨true, fun j => left j n (le_of_not_ge lo)⟩

/-- The witness only ever asks for the last destination or the current copy. -/
def fromPair (d : Relay.Pair h) (today : ∀ n, n ≤ h n) (s : Bool) : Bits h where
  choose := d.policies s
  listed z n hist j late mem := by
    rw [d.narrow s z n hist j mem] at late
    cases s
    · exact (lt_irrefl _ late)
    exact late.not_ge (today n)

theorem protects_iff (today : ∀ n, n ≤ h n) :
    Protects h a b ↔ BoundedOverlap h a b := by
  refine ⟨fun safe => bounded_iff.mpr fun many => ?_, sufficient today⟩
  obtain ⟨d, hit, _⟩ := many.attack
  let l := fromPair d today false
  let r := fromPair d today true
  obtain ⟨P, prices, left, right⟩ := safe {l} {r}
    (Set.countable_singleton _) (Set.countable_singleton _)
  obtain ⟨s, gain⟩ := (hit P prices).2
  cases s
  · exact left _ ⟨l, rfl, rfl⟩ gain
  exact right _ ⟨r, rfl, rfl⟩ gain

end Rati.LogicalInduction.Universal.Effective.Corner.Mixed
