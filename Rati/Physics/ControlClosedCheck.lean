/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMachines
public import Mathlib.Data.Fintype.Prod

/-!
# Deciding whether a proposed split lifts to the closed system

Keep triples of memories. The first has to simulate the other two
running on the two halves of the input. One refinement checks the
outputs of the tick and looks up the resulting triple in the previous
round. The memory count bounds the necessary number of rounds. This
avoids enumerating diagnostic words or functions on memory pairs.
-/

@[expose] public section

namespace Rati.Physics.Embedded

namespace ControlFamily

variable {S K T : Type} (R : ControlFamily S K T) (d : S → S → S)

/-- It suffices to find one implementation working on every pair of
mixed inputs. Taking the same implementation on both sides then forces
every individual transformation to preserve the split. -/
theorem split_iff_mix : R.Split d ↔ (∀ x, d x x = x) ∧
    (∀ x y z w, d (d x y) (d z w) = d x w) ∧
      ∀ i j, ∃ k, ∀ t x y, R.run k t (d x y) = d (R.run i t x) (R.run j t y) := by
  refine ⟨fun h => ⟨h.diag, h.rect, h.merge_inputs⟩, ?_⟩
  rintro ⟨diag, rect, mix⟩
  refine ⟨diag, rect, fun i t x y => ?_, fun i j => ?_⟩
  · obtain ⟨k, eq⟩ := mix i i
    have same (s) : R.run k t s = R.run i t s := by simpa only [diag] using eq t s s
    exact (same _).symm.trans (eq t x y)
  · obtain ⟨k, eq⟩ := mix i j
    exact ⟨k, fun t x => by simpa only [diag] using eq t x x⟩

variable [Fintype S] [DecidableEq S] [Fintype K] [Fintype T]

def check : Bool :=
  decide ((∀ x, d x x = x) ∧ (∀ x y z w, d (d x y) (d z w) = d x w) ∧
    (∀ k t x y, R.run k t (d x y) = d (R.run k t x) (R.run k t y)) ∧
    ∀ i j, ∃ k, ∀ t s, R.run k t s = d (R.run i t s) (R.run j t s))

theorem check_iff : R.check d = true ↔ R.Split d := by
  rw [check, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, e⟩ => ⟨a, b, c, e⟩, fun h => ⟨h.diag, h.rect, h.preserve, h.merge⟩⟩

end ControlFamily

namespace ClosedSystem

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] (F : ClosedSystem M S)
  (d : S → S → S)

/-- The first test concerns a single seed working for the whole unforced
history. Restricting the set of permitted initializations is allowed. -/
def checkHistory (seeds : Set M) [Fintype seeds] : Bool :=
  (F.tracePrefix seeds (Fintype.card (M × S) - 1)).check d

theorem checkHistory_iff (seeds : Set M) [Fintype seeds] :
    F.checkHistory d seeds = true ↔ (F.trajectories seeds).Split d := by
  rw [checkHistory, ControlFamily.check_iff, trajectories_split_iff]

variable [DecidableEq M]

/-- Candidates at depth n for mixing two source memories in a third.
The triple in the table is ordered as (candidate, left, right). -/
def candidates : ℕ → Finset (M × M × M)
  | 0 => Finset.univ
  | n + 1 =>
    let prev := candidates n
    Finset.univ.filter fun p => ∀ x y,
      F.act (d x y) p.1 = d (F.act x p.2.1) (F.act y p.2.2) ∧
      (F.update p.1 (d x y), F.update p.2.1 x, F.update p.2.2 y) ∈ prev

theorem candidate_succ (n : ℕ) (k i j : M) :
    (k, i, j) ∈ F.candidates d (n + 1) ↔ ∀ x y,
      F.act (d x y) k = d (F.act x i) (F.act y j) ∧
      (F.update k (d x y), F.update i x, F.update j y) ∈ F.candidates d n := by
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]

/-- An actual joint split, even on the reduced memory, supplies
a witness that survives every round. -/
theorem survives {c : F.Memory → F.Memory → F.Memory} (h : F.reduced.JointSplit d c)
    (n : ℕ) (k i j : M) (same : F.remember k = c (F.remember i) (F.remember j)) :
    (k, i, j) ∈ F.candidates d n := by
  induction n generalizing k i j with
  | zero => exact Finset.mem_univ _
  | succ n ih =>
    rw [candidate_succ]
    intro x y
    constructor
    · rw [F.reduces.act, F.reduces.act, F.reduces.act, same, h.act]
    · apply ih
      rw [F.reduces.update, F.reduces.update, F.reduces.update, same, h.update]

/-- A surviving triple works for each short experiment, including ones
that vary an intermediate input. -/
private theorem serves_probe (diag : ∀ x, d x x = x) {n : ℕ} {k i j : M}
    (ok : (k, i, j) ∈ F.candidates d n) (p q : List S) (short : p.length + q.length < n)
    (x y : S) : F.probes.run k (p, q) (d x y) =
      d (F.probes.run i (p, q) x) (F.probes.run j (p, q) y) := by
  have tail (w : List S) (x y : S) (n : ℕ) (k i j : M) (lt : w.length < n)
      (good : (k, i, j) ∈ F.candidates d n) :
      F.last k (d x y) w = d (F.last i x w) (F.last j y w) := by
    induction w generalizing n k i j x y with
    | nil =>
      cases n with
      | zero => exact (Nat.not_lt_zero _ lt).elim
      | succ n => exact ((F.candidate_succ d n _ _ _).mp good x y).1
    | cons z w ih =>
      cases n with
      | zero => exact (Nat.not_lt_zero _ lt).elim
      | succ n =>
        have step := ((F.candidate_succ d n _ _ _).mp good x y).2
        have eq := ih z z n _ _ _ (Nat.lt_of_succ_lt_succ lt) step
        rw [diag] at eq
        exact eq
  induction p generalizing n k i j with
  | nil => exact tail q x y n k i j (by simpa using short) ok
  | cons s p ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ short).elim
    | succ n =>
      have step := ((F.candidate_succ d n _ _ _).mp ok s s).2
      rw [diag] at step
      exact ih step (by simp only [List.length_cons] at short; omega)

/-- Check the rectangular laws and all pairs of source memories. -/
def checkProbe : Bool :=
  let good := F.candidates d (Fintype.card M)
  decide ((∀ x, d x x = x) ∧ (∀ x y z w, d (d x y) (d z w) = d x w) ∧
    ∀ i j, ∃ k, (k, i, j) ∈ good)

theorem checkProbe_iff : F.checkProbe d = true ↔ F.probes.Split d := by
  rw [checkProbe, decide_eq_true_eq]
  constructor
  · rintro ⟨diag, rect, mix⟩
    rw [probe_iff_bounded, ControlFamily.split_iff_mix]
    refine ⟨diag, rect, fun i j => ?_⟩
    obtain ⟨k, ok⟩ := mix i j
    refine ⟨k, fun t x y => F.serves_probe d diag ok (context _ t).1 (context _ t).2 ?_ x y⟩
    have pos := Fintype.card_pos_iff.mpr (show Nonempty M from ⟨k⟩)
    rcases t with _ | ⟨w, _ | s⟩
    · exact pos
    · have lt := w.property
      simp only [context, List.length_nil, add_zero]
      exact lt.trans_le (Nat.sub_le _ _)
    · have lt : w.val.length < Fintype.card M - 1 := w.property
      simp only [context, List.length_append, List.length_cons, List.length_nil, zero_add]
      omega
  · intro h
    obtain ⟨c, joint, _⟩ := (F.probe_iff_joint d).mp h
    refine ⟨h.diag, h.rect, fun i j => ?_⟩
    obtain ⟨k, eq⟩ := F.remember_surjective (c (F.remember i) (F.remember j))
    exact ⟨k, F.survives d joint _ k i j eq⟩

end ClosedSystem
end Rati.Physics.Embedded
