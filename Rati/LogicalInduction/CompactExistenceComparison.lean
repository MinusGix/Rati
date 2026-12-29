/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceTree

/-!
# Comparing two candidate trees without ordinal ranks

A relation lets the second tree answer every legal move in the
first. If no such relation exists, the complement of the largest
one, with its arguments exchanged, works in the other direction.
Any infinite branch then transfers from challenger to responder.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits)
namespace Comparison

abbrev Node := List ℕ
abbrev Test := Node → Prop
abbrev Relation := Node → Node → Prop
variable {A B : Test} {R : Relation} {s t : Node} {a : ℕ → ℕ}

/-- Include the empty test so a branch enforces every level, even
when a test does not define a prefix-closed tree. -/
def Legal (A : Test) (s : Node) (x : ℕ) := A [] ∧ A (s.concat x)

def Answers (A B : Test) (R : Relation) :=
  ∀ s t x, R s t → Legal A s x → ∃ y, Legal B t y ∧ R (s.concat x) (t.concat y)

def Can (A B : Test) (s t : Node) := ∃ R, R s t ∧ Answers A B R

theorem largest (A B : Test) : Answers A B (Can A B) := by
  rintro s t x ⟨R, hit, good⟩ go
  obtain ⟨y, ok, next⟩ := good s t x hit go
  exact ⟨y, ok, R, next, good⟩

theorem enter (h : ∀ x, Legal A s x →
    ∃ y, Legal B t y ∧ Can A B (s.concat x) (t.concat y)) : Can A B s t := by
  refine ⟨fun p q => Can A B p q ∨ p = s ∧ q = t, .inr ⟨rfl, rfl⟩,
    fun p q x hit go => ?_⟩
  have ok : ∃ y, Legal B q y ∧ Can A B (p.concat x) (q.concat y) := by
    rcases hit with can | ⟨rfl, rfl⟩
    · exact largest A B p q x can go
    exact h x go
  obtain ⟨y, move, next⟩ := ok
  exact ⟨y, move, .inl next⟩

theorem reverse (A B : Test) : Answers B A (fun t s => ¬ Can A B s t) := by
  intro t s y no move
  by_contra miss
  apply no
  refine enter fun x go => ⟨y, move, ?_⟩
  exact Classical.byContradiction fun bad => miss ⟨x, go, bad⟩

theorem total (A B : Test) (s t : Node) : Can A B s t ∨ Can B A t s := by
  by_cases hit : Can A B s t
  · exact .inl hit
  exact .inr ⟨_, hit, reverse A B⟩

theorem node_next (a : ℕ → ℕ) (n : ℕ) :
    node a (n+1) = (node a n).concat (a n) := by
  rw [node, List.ofFn_succ']
  rfl

def play (f : ℕ → Node → ℕ) : ℕ → Node
  | 0 => []
  | n+1 => (play f n).concat (f n (play f n))

theorem plays (f : ℕ → Node → ℕ) (n : ℕ) :
    node (fun i => f i (play f i)) n = play f n := by
  induction n with
  | zero => simp [node, play]
  | succ n ih => rw [node_next, ih, play]

theorem transfer (h : Can A B [] []) (existsA : Through A) : Through B := by
  classical
  obtain ⟨a, good⟩ := existsA
  have next (n : ℕ) (t : Node) :
      ∃ y, Can A B (node a n) t →
        Legal B t y ∧ Can A B (node a (n+1)) (t.concat y) := by
    by_cases hit : Can A B (node a n) t
    · have ok : Legal A (node a n) (a n) :=
        ⟨by simpa [node] using good 0, by rw [← node_next]; exact good _⟩
      obtain ⟨y, go, more⟩ := largest A B _ _ _ hit ok
      exact ⟨y, fun _ => ⟨go, by rw [node_next]; exact more⟩⟩
    exact ⟨0, fun yes => (hit yes).elim⟩
  choose f rule using next
  have run (n) : Can A B (node a n) (play f n) := by
    induction n with
    | zero => simpa [play, node] using h
    | succ n ih => exact (rule _ _ ih).2
  refine ⟨fun i => f i (play f i), fun n => ?_⟩
  rw [plays]
  cases n with
  | zero => exact (rule _ _ (run 0)).1.1
  | succ n => exact (rule _ _ (run n)).1.2

end Comparison

end Existence

end Rati.LogicalInduction.Compact
