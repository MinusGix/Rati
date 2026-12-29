/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptiveProgram

/-!
# Certifying a forecast on two fresh coordinates

A row specifies two programs, a finite reply history and a rational
amplitude. From that history simulate the programs on a constant pair of
quotes and look for a date when both forecasts are nonzero. A certificate
gives a bounded computation of these two answers including the question
on the last day. Its validity survives any change to the last day's
prices preserving that one scalar answer.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Diagonal

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

open Inspection

abbrev Job := (Code × Code) × List ℚ × ℚ
abbrev Ticket := ((ℕ × ℕ) × State) × Order × ℚ × ℚ

def job (a : ℕ) : Job :=
  (Encodable.decode a : Option Job).getD ((.zero, .zero), [], 0)

def ticket (s : ℕ) : Ticket :=
  (Encodable.decode s : Option Ticket).getD (((0, 0), 0, []), [], 0, 0)

theorem job_encode (x : Job) : job (encode x) = x := by simp [job]
theorem ticket_encode (x : Ticket) : ticket (encode x) = x := by simp [ticket]

def left (a : ℕ) := 2 * a
def right (a : ℕ) := 2 * a + 1
def start (a : ℕ) := (job a).2.1.length
def baseline (a j : ℕ) : ℚ := if j / 2 = a then (job a).2.2 else 0

theorem baseline_left (a : ℕ) : baseline a (left a) = (job a).2.2 := by
  exact ite_eq_left (by unfold left; omega)

theorem baseline_right (a : ℕ) : baseline a (right a) = (job a).2.2 := by
  exact ite_eq_left (by unfold right; omega)

/-- Iterate the existing bounded inspector from the specified past. -/
def previous (a t k : ℕ) : Option State :=
  (advance (job a).1.1 (baseline a) t)^[k] (some (0, (job a).2.1))

def day (a s : ℕ) := start a + (ticket s).1.1.1
def order (s : ℕ) := (ticket s).2.1

def updated (a s : ℕ) := (ticket s).1.2.2 ++ [price (baseline a) (order s)]

/-- Check all intermediate orders and the final price of each coordinate. -/
def Verified (a s : ℕ) : Prop :=
  let t := (ticket s).1.1.2
  previous a t (ticket s).1.1.1 = some (ticket s).1.2 ∧
  attempt (job a).1.1 t (encode (ticket s).1.2.2) = some (order s) ∧
  attempt (job a).1.2 t (encode (updated a s, left a)) = some (ticket s).2.2.1 ∧
  attempt (job a).1.2 t (encode (updated a s, right a)) = some (ticket s).2.2.2 ∧
  (ticket s).2.2.1 ≠ 0 ∧ (ticket s).2.2.2 ≠ 0

/-- Use the least certificate code, which need not certify the earliest date. -/
def Fires (a s : ℕ) : Prop := Verified a s ∧ ∀ u < s, ¬ Verified a u

variable {a s t k : ℕ} {P : Market ℕ ℚ} {y : ℕ → ℚ} {Q : Market ℕ ℚ}

theorem Fires.unique {u : ℕ} (h : Fires a s) (g : Fires a u) : s = u :=
  le_antisymm (le_of_not_gt fun lt => h.2 _ lt g.1) (le_of_not_gt fun lt => g.2 _ lt h.1)

theorem fires_of_verified (has : ∃ s, Verified a s) : ∃ s, Fires a s := by
  classical
  exact ⟨Nat.find has, Nat.find_spec has, fun _ h => Nat.find_min has h⟩

private theorem previous_succ (a t k : ℕ) :
    previous a t (k + 1) = advance (job a).1.1 (baseline a) t (previous a t k) := by
  rw [previous, Function.iterate_succ_apply']
  rfl

private theorem previous_eventually (initial : history y (start a) = (job a).2.1)
    (tail : ∀ i ≥ start a, P i = baseline a) (replies : MovingReplies (job a).1.1 P y)
    (k : ℕ) : ∃ n T, ∀ t ≥ T, previous a t k = some (n, history y (start a + k)) := by
  induction k with
  | zero => exact ⟨0, 0, fun _ _ => by simp [previous, initial]⟩
  | succ k ih =>
    obtain ⟨m, T, prev⟩ := ih
    obtain ⟨o, done, quote⟩ := replies (start a + k)
    rw [tail _ (Nat.le_add_right ..)] at quote
    obtain ⟨U, asking⟩ := eventually done
    refine ⟨max m (width o), max T U, fun t ht => ?_⟩
    rw [previous_succ, prev t (le_of_max_le_left ht)]
    simp only [advance, Option.bind_some, asking t (le_of_max_le_right ht),
      Option.map_some, Nat.add_succ, history_succ, price_eq, quote]

/-- Whenever both prices are eventually nonzero on a promised constant
continuation, a successful bounded computation can be found. -/
theorem fires_of_run (initial : history y (start a) = (job a).2.1)
    (tail : ∀ i ≥ start a, P i = baseline a) (replies : MovingReplies (job a).1.1 P y)
    (quotes : Quotes (job a).1.2 y Q) (k : ℕ)
    (l : Q (start a + k) (left a) ≠ 0) (r : Q (start a + k) (right a) ≠ 0) :
    ∃ s, Fires a s := by
  apply fires_of_verified
  let i := start a + k
  obtain ⟨m, T, prev⟩ := previous_eventually initial tail replies k
  obtain ⟨o, done, answer⟩ := replies i
  rw [tail _ (Nat.le_add_right ..)] at answer
  obtain ⟨U, asking⟩ := eventually done
  obtain ⟨V, first⟩ := eventually (quotes i (left a))
  obtain ⟨X, second⟩ := eventually (quotes i (right a))
  let t := max (max T U) (max V X)
  let x : Ticket := (((k, t), m, history y i), o, Q i (left a), Q i (right a))
  have update : updated a (encode x) = history y (i + 1) := by
    simp only [updated, order, ticket_encode, x, history_succ, price_eq, answer]
  refine ⟨encode x, ?_⟩
  simp only [Verified, order, ticket_encode, update, x]
  exact ⟨prev t (by unfold t; omega), asking t (by unfold t; omega),
    first t (by unfold t; omega), second t (by unfold t; omega), l, r⟩

private theorem previous_sound {state : State}
    (ok : previous a t k = some state)
    (initial : history (transcript (job a).1.1 P) (start a) = (job a).2.1)
    (early : ∀ i ≥ start a, i < start a + k → P i = baseline a) :
    history (transcript (job a).1.1 P) (start a + k) = state.2 := by
  induction k generalizing state with
  | zero =>
    change some (0, (job a).2.1) = some state at ok
    cases ok
    exact initial
  | succ k ih =>
    rw [previous_succ] at ok
    obtain ⟨prev, done, result⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨o, asks, eq⟩ := Option.map_eq_some_iff.mp result
    cases eq
    have h := ih done (fun i hi lt => early i hi (by omega))
    rw [Nat.add_succ, history_succ, transcript_step, h, complete_eq (sound asks),
      early _ (Nat.le_add_right ..) (by omega), price_eq]

/-- The verified transcript itself supplies the next input history. -/
theorem Fires.updated_history (hit : Fires a s)
    (initial : history (transcript (job a).1.1 P) (start a) = (job a).2.1)
    (early : ∀ i ≥ start a, i < day a s → P i = baseline a)
    (same : value (P (day a s)) (shares (order s)) = value (baseline a) (shares (order s))) :
    history (transcript (job a).1.1 P) (day a s + 1) = updated a s := by
  have before : history (transcript (job a).1.1 P) (day a s) = (ticket s).1.2.2 :=
    previous_sound hit.1.1 initial early
  rw [history_succ, transcript_step, before, complete_eq (sound hit.1.2.1), same, updated, price_eq]

/-- The last day's order is already fixed by the earlier history.
Keeping its scalar price exactly the same preserves both forecasts. -/
theorem Fires.forecast (hit : Fires a s)
    (initial : history (transcript (job a).1.1 P) (start a) = (job a).2.1)
    (early : ∀ i ≥ start a, i < day a s → P i = baseline a)
    (same : value (P (day a s)) (shares (order s)) = value (baseline a) (shares (order s))) :
    let Q := read (job a).1.2 (transcript (job a).1.1 P)
    Q (day a s) (left a) ≠ 0 ∧ Q (day a s) (right a) ≠ 0 := by
  obtain ⟨_, _, first, second, l, r⟩ := hit.1
  have final := hit.updated_history initial early same
  simp only [read, final, complete_eq (sound first), complete_eq (sound second)]
  exact ⟨l, r⟩

end Rati.LogicalInduction.Universal.Groups.Program.Diagonal
