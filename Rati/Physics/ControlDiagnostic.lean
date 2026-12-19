/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFeedbackGoals

/-!
# Reversible diagnosis

In a finite machine the domains on which every experiment can be
undone are exactly the subsets of minimum images. There one fixed
nonadaptive experiment can collect all usable sensor distinctions
and then restore the original physical state.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X O A : Type} (E : EditAction X A)

/-- Each experiment has a uniform continuation recovering the original
input on the specified domain. The recovery may depend on the experiment. -/
def Restorable (D : Set X) : Prop :=
  ∀ u, ∃ r, ∀ x ∈ D, E.execute r (E.execute u x) = x

theorem restorable_iff [Finite X] (D : Set X) :
    E.Restorable D ↔ ∃ b : E.Mark, D ⊆ b.val := by
  constructor
  · intro ok
    obtain ⟨b⟩ := E.mark_nonempty
    obtain ⟨u, hit⟩ := b.property.realized
    obtain ⟨v, undo⟩ := ok u
    refine ⟨⟨_, b.property.follow v⟩, fun x hx => ⟨_, ?_, undo x hx⟩⟩
    rw [← hit]
    exact ⟨x, rfl⟩
  · rintro ⟨b, sub⟩ u
    obtain ⟨v, ok⟩ := b.undo u
    exact ⟨v, fun x hx => ok x (sub hx)⟩

/-- On the whole state space the criterion is simply reversibility of
the primitive operations. On a prepared domain they may be many-to-one
outside that domain. -/
theorem restorable_univ_iff [Finite X] :
    E.Restorable Set.univ ↔ ∀ a, Function.Injective (fun x => E.move x a) := by
  constructor
  · intro h a x y e
    obtain ⟨r, undo⟩ := h [a]
    exact (undo x trivial).symm.trans ((congrArg (E.execute r) e).trans (undo y trivial))
  · intro ok
    obtain ⟨b⟩ := E.mark_nonempty
    obtain ⟨w, hit⟩ := b.property.realized
    have inj : Function.Injective (E.execute w) := by
      clear hit
      induction w with
      | nil => exact Function.injective_id
      | cons a _ ih => exact ih.comp (ok a)
    apply (E.restorable_iff _).mpr
    exact ⟨b, fun x _ => by rw [← hit]; exact Finite.surjective_of_injective inj x⟩

/-- No blind experiment can ever tell the states apart. -/
def indist (sense : X → O) : Setoid X where
  r x y := ∀ u, sense (E.execute u x) = sense (E.execute u y)
  iseqv := ⟨fun _ _ => rfl, fun h u => (h u).symm, fun h g u => (h u).trans (g u)⟩

def blind : (u : List A) → Plan O A u.length
  | [] => .done
  | a :: u => .step (fun _ => a) (fun _ => blind u)

variable (sense : X → O)

theorem blind_run (u : List A) : (blind u).run (E.feedback sense) = E.execute u := by
  induction u with
  | nil => rfl
  | cons a u ih => exact funext fun x => congrFun ih (E.move x a)

def log (u : List A) := (blind u).readings (E.feedback sense)

theorem log_length (u : List A) (x : X) : (E.log sense u x).length = u.length := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact congrArg Nat.succ (ih (E.move x a))

theorem log_append (u v : List A) (x : X) :
    E.log sense (u ++ v) x = E.log sense u x ++ E.log sense v (E.execute u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact congrArg (List.cons (sense x)) (ih (E.move x a))

theorem log_eq {x y : X} (h : E.indist sense x y) (u : List A) :
    E.log sense u x = E.log sense u y := by
  induction u generalizing x y with
  | nil => rfl
  | cons a u ih =>
    exact congrArg₂ List.cons (h []) (ih (x := E.move x a) (y := E.move y a)
      (fun v => h (a :: v)))

/-- Feedback does not reveal extra distinctions. On every entire class
a single command word reproduces the plan, including its timing. -/
theorem trace_cell {n} (p : Plan O A n) (x : X) :
    ∃ u : List A, u.length = n ∧
      ∀ y, E.indist sense x y → p.run (E.feedback sense) y = E.execute u y := by
  induction p generalizing x with
  | done => exact ⟨[], rfl, fun _ _ => rfl⟩
  | step send next ih =>
    let a := send (sense x)
    obtain ⟨u, len, ok⟩ := ih (sense x) (E.move x a)
    refine ⟨a :: u, by simp [len], fun y h => ?_⟩
    rw [Plan.run, show (E.feedback sense).sense y = sense x from (h []).symm]
    exact ok (E.move y a) (fun v => h (a :: v))

/-- A fixed list of commands restores the input and learns everything
about it that can ever affect a sensor reading. -/
def Diagnostic (D : Set X) (u : List A) : Prop :=
  (∀ x ∈ D, E.execute u x = x) ∧
    ∀ x ∈ D, ∀ y ∈ D, E.log sense u x = E.log sense u y ↔ E.indist sense x y

variable {E sense} {D : Set X}

theorem Restorable.diagnostic [Finite X] [Nonempty A] (h : E.Restorable D) (sense : X → O) :
    ∃ u, E.Diagnostic sense D u := by
  classical
  have separates (x y : X) :
      ∃ u, (∀ z ∈ D, E.execute u z = z) ∧
        (E.log sense u x = E.log sense u y → E.indist sense x y) := by
    by_cases eq : E.indist sense x y
    · exact ⟨[], fun _ _ => rfl, fun _ => eq⟩
    change ¬ ∀ u, sense (E.execute u x) = sense (E.execute u y) at eq
    push Not at eq
    obtain ⟨u, ne⟩ := eq
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨r, undo⟩ := h (u ++ [a])
    refine ⟨u ++ [a] ++ r, fun z hz => by rw [execute_append, undo _ hz], fun e => ?_⟩
    rw [List.append_assoc, log_append _ _ u, log_append _ _ u] at e
    have tail := List.append_inj_right e (by rw [log_length, log_length])
    exact (ne (List.cons.inj tail).1).elim
  have test (s : Finset (X × X)) :
      ∃ u, (∀ z ∈ D, E.execute u z = z) ∧
        ∀ x ∈ D, ∀ y ∈ D, (x, y) ∈ s → E.log sense u x = E.log sense u y →
          E.indist sense x y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], fun _ _ => rfl, by simp⟩
    | @insert e s _ ih =>
      obtain ⟨u, fixed, done⟩ := ih
      obtain ⟨v, also, next⟩ := separates e.1 e.2
      refine ⟨u ++ v, fun z hz => by rw [execute_append, fixed z hz, also z hz], ?_⟩
      intro x hx y hy mem eq
      rw [log_append, log_append, fixed x hx, fixed y hy] at eq
      have len : (E.log sense u x).length = (E.log sense u y).length := by
        rw [log_length, log_length]
      rcases Finset.mem_insert.mp mem with rfl | old
      · exact next (List.append_inj_right eq len)
      · exact done x hx y hy old (List.append_inj_left eq len)
  let _ := Fintype.ofFinite (X × X)
  obtain ⟨u, fixed, good⟩ := test Finset.univ
  exact ⟨u, fixed, fun x hx y hy => ⟨good x hx y hy (Finset.mem_univ _),
    fun eq => E.log_eq sense eq u⟩⟩

end Rati.Physics.EditAction
