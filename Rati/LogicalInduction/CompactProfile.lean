/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactReads

/-!
# Classes of sets of binary histories

A set is closed when exclusion is witnessed by a finite prefix.
The two further operations used here are countable union and
countable intersection. They will describe exactly the safe
histories for one funded trader and for countably many traders.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

abbrev Bits := ℕ → Bool

def Same (n : ℕ) (u v : Bits) := ∀ j < n, u j = v j

def Closed (S : Set Bits) := ∀ u, u ∉ S → ∃ n, ∀ v, Same n u v → v ∉ S

def FSigma (S : Set Bits) :=
  ∃ A : ℕ → Set Bits, (∀ i, Closed (A i)) ∧ ∀ u, u ∈ S ↔ ∃ i, u ∈ A i

/-- Countable intersection of countable unions of closed sets. -/
def PiThree (S : Set Bits) :=
  ∃ A : ℕ → Set Bits, (∀ i, FSigma (A i)) ∧ ∀ u, u ∈ S ↔ ∀ i, u ∈ A i

/-- The union of an Fσ set and a Gδ set. -/
def Single (S : Set Bits) :=
  ∃ B C : Set Bits, FSigma B ∧ FSigma C ∧ ∀ u, u ∈ S ↔ u ∈ B ∨ u ∉ C

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}

theorem Same.refl (n : ℕ) (u : Bits) : Same n u u := fun _ _ => rfl
theorem Same.symm (h : Same n u v) : Same n v u := fun _ lt => (h _ lt).symm
theorem Same.mono (h : Same n u v) (le : m ≤ n) : Same m u v := fun _ lt => h _ (lt.trans_le le)

theorem Same.trans {w : Bits} (a : Same n u v) (b : Same n v w) :
    Same n u w := fun _ lt => (a _ lt).trans (b _ lt)

theorem prefix_bound {X : Type*} {f : Bits → X} (h : Reads f) (u : Bits) :
    ∃ n, ∀ v, Same n u v → f u = f v := by
  obtain ⟨s, test⟩ := h u
  exact ⟨s.sup id + 1, fun v eq => test v fun j hj =>
    eq j (Nat.lt_succ_of_le (le_sup (f := id) hj))⟩

theorem closed_test {X : Type*} {f : Bits → X} (h : Reads f) (p : X → Prop) :
    Closed {u | p (f u)} := by
  intro u bad
  obtain ⟨n, ok⟩ := prefix_bound h u
  exact ⟨n, fun v same yes => bad (show p (f u) from (ok v same).symm ▸ (show p (f v) from yes))⟩

theorem closed_all {ι : Type*} {B : ι → Set Bits} (each : ∀ i, Closed (B i)) :
    Closed {u | ∀ i, u ∈ B i} := by
  intro u bad
  obtain ⟨i, out⟩ := not_forall.mp bad
  obtain ⟨n, ok⟩ := each i u out
  exact ⟨n, fun v same yes => ok v same (yes i)⟩

theorem Closed.fsigma (h : Closed S) : FSigma S :=
  ⟨fun _ => S, fun _ => h, fun _ => ⟨fun yes => ⟨0, yes⟩, fun ⟨_, yes⟩ => yes⟩⟩

/-- A finite prefix witnessing nonmembership continues to do so on
the entire cylinder of histories with that prefix. -/
theorem Closed.compl (h : Closed S) : FSigma Sᶜ := by
  let A (n : ℕ) : Set Bits := {u | ∀ v, Same n u v → v ∉ S}
  refine ⟨A, fun n u bad => ⟨n, fun v same yes => bad ?_⟩, ?_⟩
  · exact fun y eq => yes y (same.symm.trans eq)
  exact fun u => ⟨h u, fun ⟨n, ok⟩ => ok u (Same.refl n _)⟩

theorem FSigma.piThree (h : FSigma S) : PiThree S :=
  ⟨fun _ => S, fun _ => h, fun _ => ⟨fun yes _ => yes, fun all => all 0⟩⟩

theorem FSigma.compl (h : FSigma S) : PiThree Sᶜ := by
  obtain ⟨A, good, eq⟩ := h
  exact ⟨fun i => (A i)ᶜ, fun i => (good i).compl,
    fun u => (eq u).not.trans not_exists⟩

end Rati.LogicalInduction.Compact.Profile
