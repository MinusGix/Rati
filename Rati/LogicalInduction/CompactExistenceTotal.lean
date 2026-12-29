/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceChoice

/-!
# A tree with witnesses everywhere and no Borel first choice

Place one bit at the root to choose which analytic statement to
witness. Even deciding if the first symbol is zero cannot be done
by a Borel rule that is compatible with some branch at each input.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits)
namespace Comparison

variable {L M : Bits → Test} {u v : Bits} {s t : Node}

def join (L M : Bits → Test) (u : Bits) : Test
  | [] => True
  | x :: xs => if x = 0 then L u xs else M u xs

theorem join_level (l : Level L) (r : Level M) : Level (join L M) := by
  rintro (_ | ⟨x, xs⟩) u v eq
  · exact Iff.rfl
  have same := eq.mono (Nat.le_succ xs.length)
  simp only [join, l xs u v same, r xs u v same]

def tail (a : ℕ → ℕ) (n : ℕ) := a (n+1)

def push (x : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => a i

theorem tail_push (x) (a) : tail (push x a) = a := funext fun _ => rfl

theorem joined (L M : Bits → Test) (u : Bits) (a : ℕ → ℕ) :
    (∀ n, join L M u (node a n)) ↔
      ∀ n, if a 0 = 0 then L u (node (tail a) n) else M u (node (tail a) n) := by
  have next (n) : node a (n+1) = a 0 :: node (tail a) n := List.ofFn_succ
  constructor
  · intro all n
    simpa only [next, join] using all (n+1)
  intro all n
  cases n with
  | zero => simp [node, join]
  | succ n => rw [next, join]; exact all n

theorem join_ok (yes : Through (L u) ∨ Through (M u)) : Through (join L M u) := by
  rcases yes with ⟨a, good⟩ | ⟨a, good⟩
  · exact ⟨push 0 a, (joined ..).mpr fun n => by rw [tail_push]; simpa [push] using good n⟩
  exact ⟨push 1 a, (joined ..).mpr fun n => by rw [tail_push]; simpa [push] using good n⟩

def Obstruction (L : Bits → Test) :=
  ∀ S : Set Bits, Borel S →
    (∀ u, ∃ a, (∀ n, L u (node a n)) ∧ (u ∈ S ↔ a 0 = 0)) → False

theorem obstruction :
    ∃ L, Level L ∧ (∀ u, Through (L u)) ∧ Obstruction L := by
  obtain ⟨L, good, law⟩ := left_analytic.tree
  obtain ⟨M, valid, eq⟩ := right_analytic.tree
  refine ⟨join L M, join_level good valid, fun u => join_ok
    ((or_congr (law u) (eq u)).mp (cover u)), fun S form pick => no_split form ?_ ?_⟩
  · intro u hit
    obtain ⟨a, path, same⟩ := pick u
    exact (law _).mpr ⟨tail a, fun n => by
      simpa only [ite_eq_left (same.mp hit)] using (joined ..).mp path n⟩
  intro u miss
  obtain ⟨a, path, same⟩ := pick u
  exact (eq _).mpr ⟨tail a, fun n => by
    simpa only [ite_eq_right (mt same.mpr miss)] using (joined ..).mp path n⟩

end Comparison

end Existence

end Rati.LogicalInduction.Compact
