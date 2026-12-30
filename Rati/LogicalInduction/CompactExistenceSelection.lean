/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistencePick

/-!
# Choosing an infinite path by Borel prefix tests

If the fiber of solutions is closed and every prescribed finite
prefix has a Borel extension test, a total Borel rule can choose a
solution whenever one exists. No compactness of the alphabet or
effectivity of the extension tests is used here.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits)
variable {α β ι : Type*} {f : Bits → α} {S : Set Bits} {U : ι → Set Bits}

def Viable (R : Bits → (ℕ → α) → Prop) {n : ℕ} (p : Fin n → α) : Set Bits :=
  {u | ∃ x, R u x ∧ ∀ i : Fin n, p i = x i.val}

namespace Selection

variable {R : Bits → (ℕ → α) → Prop} {n : ℕ} {u : Bits}

def step (p : Fin n → α) (x : α) : Fin (n+1) → α :=
  Fin.snoc (α := fun _ => α) p x

theorem previous (p : Fin n → α) (x : α) (i : Fin n) : step p x i.castSucc = p i :=
  Fin.snoc_castSucc (α := fun _ => α) x p i

theorem advance (p : Fin n → α) (h : u ∈ Viable R p) :
    ∃ x, u ∈ Viable R (step p x) := by
  obtain ⟨a, yes, same⟩ := h
  refine ⟨a n, a, yes, fun i => ?_⟩
  induction i using Fin.lastCases with
  | last => exact Fin.snoc_last (α := fun _ => α) _ _
  | cast i => exact (previous _ _ _).trans (same i)

variable (move : ∀ n, (Fin n → α) → Bits → α)

def history (u : Bits) : (n : ℕ) → Fin n → α
  | 0 => Fin.elim0
  | n+1 => step (history u n) (move n (history u n) u)

def path (u : Bits) (n : ℕ) : α := history move u (n+1) (Fin.last n)

theorem initial (n : ℕ) (i : Fin n) : history move u n i = path move u i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rfl
    | cast i =>
      rw [history, previous]
      exact ih i

theorem measurable [Countable α] (seen : ∀ n p, Observable (move n p)) (n : ℕ) :
    Observable fun u => history move u n := by
  induction n with
  | zero => exact Observable.const _
  | succ n ih =>
    simp only [history]
    exact ih.bind (g := fun p u => step p (move n p u)) fun p => (seen _ p).map (step p)

theorem limit (keep : ∀ n p u, u ∈ Viable R p → u ∈ Viable R (step p (move n p u)))
    (closed : Closed {x | R u x}) (ok : ∃ x, R u x) : R u (path move u) := by
  have viable (n) : u ∈ Viable R (history move u n) := by
    induction n with
    | zero =>
      obtain ⟨x, yes⟩ := ok
      exact ⟨x, yes, fun i => Fin.elim0 i⟩
    | succ n ih => exact keep _ _ _ ih
  by_contra no
  obtain ⟨n, bad⟩ := closed (path move u) no
  obtain ⟨x, yes, same⟩ := viable n
  exact bad x (fun j lt => (initial move n ⟨j, lt⟩).symm.trans (same _)) yes

end Selection

theorem select_closed [Countable α] [Nonempty α] {R : Bits → (ℕ → α) → Prop}
    (closed : ∀ u, Closed {x | R u x})
    (test : ∀ n (p : Fin n → α), Borel (Viable R p)) :
    ∃ f : Bits → ℕ → α, (∀ n, Observable fun u => f u n) ∧
      ∀ u, (∃ x, R u x) → R u (f u) := by
  choose move seen ok using fun n (p : Fin n → α) =>
    Borel.pick (U := fun x => Viable R (Selection.step p x)) (fun _ => test _ _)
  refine ⟨Selection.path move, fun n =>
    (Selection.measurable move seen (n+1)).map (fun p => p (Fin.last n)), fun u =>
    Selection.limit move ?_ (closed u)⟩
  exact fun n p v hit => ok n p v (Selection.advance p hit)

end Existence

end Rati.LogicalInduction.Compact
