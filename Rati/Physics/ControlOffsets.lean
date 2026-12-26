/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlNeutral

/-!
# A finite set of clock choices

A phase is represented by an offset k. Admissible lengths are k plus
any duration at which the domain can be restored by a fixed word.
Every response is represented at one of finitely many such offsets.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A O : Type} (E : EditAction X A) (D : Set X)

/-- Allow any deadline that exceeds a given offset by a neutral duration. -/
def Offset (k n : ℕ) : Prop := k ≤ n ∧ E.Neutral D (n - k)

theorem offset_zero (n : ℕ) : E.Offset D 0 n ↔ E.Neutral D n := by simp [Offset]

variable {E D} {n k m : ℕ}

theorem Offset.add (h : E.Offset D k n) (g : E.Neutral D m) : E.Offset D k (n + m) := by
  obtain ⟨le, ok⟩ := h
  exact ⟨by omega, by rw [show n + m - k = n - k + m by omega]; exact ok.add g⟩

theorem Neutral.multiple (h : E.Neutral D n) (m : ℕ) : E.Neutral D (m * n) := by
  induction m with
  | zero => rw [zero_mul]; exact .zero
  | succ m ih => rw [Nat.succ_mul]; exact ih.add h

/-- Any one positive return time bounds the number of offsets needed. -/
theorem Neutral.offset (h : E.Neutral D m) (n : ℕ) : E.Offset D (n % m) n := by
  have eq : n % m + n / m * m = n := by rw [Nat.mul_comm, Nat.mod_add_div]
  exact ⟨by omega, by rw [show n - n % m = n / m * m by omega]; exact h.multiple _⟩

/-- Align the initial neutral-length portions, then append each
individual suffix of length k. -/
theorem align_offsets {I : Type} [Finite I] (w : I → List A)
    (ok : ∀ i, E.Offset D k (w i).length) :
    ∃ n, E.Offset D k n ∧ ∀ i, ∃ v : List A, v.length = n ∧
      ∀ x ∈ D, E.execute v x = E.execute (w i) x := by
  let left i := (w i).take ((w i).length - k)
  have good (i) : E.Neutral D (left i).length := by
    rw [show left i = _ from rfl, List.length_take, min_eq_left (Nat.sub_le ..)]
    exact (ok i).2
  obtain ⟨n, free, each⟩ := align left good
  refine ⟨n + k, ⟨by omega, by simpa⟩, fun i => ?_⟩
  obtain ⟨v, len, eq⟩ := each i
  refine ⟨v ++ (w i).drop ((w i).length - k), ?_, fun x hx => ?_⟩
  · rw [List.length_append, List.length_drop, len]
    have := (ok i).1
    omega
  · rw [execute_append, eq x hx, ← execute_append, List.take_append_drop]

variable [Finite X] [Nonempty A]

omit [Finite X] in
theorem Restorable.positive (h : E.Restorable D) :
    ∃ m, 0 < m ∧ E.Neutral D m := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨r, undo⟩ := h [a]
  exact ⟨_, Nat.succ_pos r.length, a :: r, rfl, undo⟩

/-- The only shared timing choice between observation cells is an
offset. Within one offset there are no cross-cell constraints. -/
theorem Restorable.offset_iff (h : E.Restorable D) (sense : X → O)
    (goal : X → X → Prop) (k : ℕ) :
    (∃ n, E.Offset D k n ∧ (E.feedback sense).Can goal n id D) ↔
      ∀ x ∈ D, ∃ w : List A, E.Offset D k w.length ∧
        ∀ y ∈ D, E.indist sense x y → goal y (E.execute w y) := by
  constructor
  · rintro ⟨n, offset, can⟩ x hx
    obtain ⟨w, len, ok⟩ := cellWords_of_can can x hx
    exact ⟨w, len.symm ▸ offset, ok⟩
  · intro good
    choose w ok works using fun x : D => good x.val x.property
    obtain ⟨n, offset, each⟩ := align_offsets w ok
    have cells : E.CellWords sense D goal n := by
      intro x hx
      obtain ⟨v, len, eq⟩ := each ⟨x, hx⟩
      exact ⟨v, len, fun y hy same => by rw [eq y hy]; exact works ⟨x, hx⟩ y hy same⟩
    obtain ⟨u, test⟩ := h.diagnostic sense
    exact ⟨_, offset.add ⟨u, rfl, test.1⟩, test.run (test.dispatch cells)⟩

end Rati.Physics.EditAction
