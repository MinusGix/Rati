/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.Propagation
public import Mathlib.Data.Fintype.Fin

/-!
# Bounded memory for successive reports

A clocked reader can see the tick and the current report. Only its state
persists. Each new report comes from a distinct component carrying one bit.
-/

@[expose] public section

namespace Rati.Physics.Stream

abbrev Report := Option Bool
abbrev Log := List Report

/-- A missing report is an erasure. Reporting the opposite bit costs one fault. -/
def Valid (e f : ℕ) (b : Bool) (xs : Log) : Prop :=
  xs.count none ≤ e ∧ xs.count (some (!b)) ≤ f

/-- The sequential promise is exactly the earlier physical model with
one live route per component. -/
theorem possible_iff {n : ℕ} (e f : ℕ) (b : Bool) (o : Fin n → Report) :
    Trace.Possible (fun i => {i}) (fun _ => true) e f b o ↔ Valid e f b (List.ofFn o) := by
  simp only [Valid, List.count_eq_countP, List.countP_ofFn, beq_iff_eq]
  constructor
  · rintro ⟨Z, F, hz, hf, reports⟩
    simp only [true_and, Finset.disjoint_singleton_left] at reports
    constructor
    · apply le_trans _ hz
      apply Finset.card_le_card
      intro i hi
      by_contra h
      specialize reports i
      rw [ite_eq_left h] at reports
      obtain ⟨v, hv, _⟩ := reports
      rw [(Finset.mem_filter.mp hi).2] at hv
      contradiction
    · apply le_trans _ hf
      apply Finset.card_le_card
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      specialize reports i
      split at reports
      · obtain ⟨v, hv, good⟩ := reports
        by_contra bad
        rw [good bad, he] at hv
        cases b <;> contradiction
      · rw [he] at reports
        contradiction
  · rintro ⟨hz, hf⟩
    refine ⟨_, _, hz, hf, fun i => ?_⟩
    cases h : o i with
    | none => simp [h]
    | some v => cases b <;> cases v <;> simp [h]

theorem counts (xs : Log) :
    xs.count none + xs.count (some false) + xs.count (some true) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with _ | (_ | _) <;> simp <;> omega

/-- The cut between two ticks has no storage beyond M. -/
structure Reader (M : Type) where
  start : M
  step : ℕ → M → Report → M
  finish : M → Bool

namespace Reader

variable {M : Type} (r : Reader M)

def advance (t : ℕ) (s : M) : Log → M
  | [] => s
  | a :: xs => advance (t + 1) (r.step t s a) xs

def state (xs : Log) : M := r.advance 0 r.start xs

def Exact (e f n : ℕ) : Prop :=
  ∀ b (xs : Log), xs.length = n → Valid e f b xs → r.finish (r.state xs) = b

theorem advance_append (t : ℕ) (s : M) (xs ys : Log) :
    r.advance t s (xs ++ ys) = r.advance (t + xs.length) (r.advance t s xs) ys := by
  induction xs generalizing t s with
  | nil => simp [advance]
  | cons a xs ih =>
    rw [List.cons_append, advance, ih, advance, List.length_cons]
    congr 1
    omega

theorem state_append (xs ys : Log) :
    r.state (xs ++ ys) = r.advance xs.length (r.state xs) ys := by
  simp [state, advance_append]

theorem state_step (xs : Log) (a : Report) :
    r.state (xs ++ [a]) = r.step xs.length (r.state xs) a := by
  rw [state_append, advance, advance]

/-- No future input can undo a merger of histories at the same tick. -/
theorem same_future {x y : Log} (time : x.length = y.length) (eq : r.state x = r.state y)
    (z : Log) : r.state (x ++ z) = r.state (y ++ z) := by
  rw [state_append, state_append, time, eq]

/-- Count the state values used after t reports, including on arbitrary inputs. -/
def Reached (t : ℕ) (s : M) : Prop := ∃ xs : Log, xs.length = t ∧ r.state xs = s

noncomputable def width [Fintype M] (t : ℕ) : ℕ := by
  classical
  exact Fintype.card {s // r.Reached t s}

theorem width_le [Fintype M] (t : ℕ) : r.width t ≤ Fintype.card M := by
  classical
  exact Fintype.card_le_of_injective _ (Subtype.val_injective (p := r.Reached t))

end Reader

end Rati.Physics.Stream
