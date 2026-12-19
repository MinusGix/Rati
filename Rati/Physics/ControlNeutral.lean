/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlNormalForm

/-!
# Eliminating the shared deadline across observation cells

A duration is neutral on a domain when some blind word of that duration
acts as the identity there. Restricting to neutral durations lets each
cell choose its own word without coordinating with any other cell. For
uniform guarantees from an unknown start this restriction costs nothing.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A O : Type} (E : EditAction X A) (D : Set X)

/-- A duration at which the domain can be left pointwise unchanged. -/
def Neutral (n : ℕ) : Prop :=
  ∃ w : List A, w.length = n ∧ ∀ x ∈ D, E.execute w x = x

/-- Any two choices on different observation cells can use unrelated
durations, provided each duration is neutral on the full domain. -/
def IndependentWords (sense : X → O) (goal : X → X → Prop) : Prop :=
  ∀ x ∈ D, ∃ w : List A, E.Neutral D w.length ∧
    ∀ y ∈ D, E.indist sense x y → goal y (E.execute w y)

variable {E D} {sense : X → O} {goal : X → X → Prop} {n k : ℕ}

theorem Neutral.zero : E.Neutral D 0 := ⟨[], rfl, fun _ _ => rfl⟩

theorem Neutral.add (h : E.Neutral D n) (g : E.Neutral D k) :
    E.Neutral D (n + k) := by
  obtain ⟨u, rfl, a⟩ := h
  obtain ⟨v, rfl, b⟩ := g
  exact ⟨u ++ v, List.length_append, fun x hx => by rw [execute_append, a x hx, b x hx]⟩

/-- Align finitely many scripts of individually neutral lengths without
altering their effects on the starting domain. -/
theorem align {I : Type} [Finite I] (w : I → List A)
    (ok : ∀ i, E.Neutral D (w i).length) :
    ∃ n, E.Neutral D n ∧ ∀ i, ∃ v : List A, v.length = n ∧
      ∀ x ∈ D, E.execute v x = E.execute (w i) x := by
  classical
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ n, E.Neutral D n ∧ ∀ i ∈ s, ∃ v : List A, v.length = n ∧
      ∀ x ∈ D, E.execute v x = E.execute (w i) x by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Neutral.zero, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨n, good, each⟩ := ih
    refine ⟨_, good.add (ok i), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · obtain ⟨u, len, fixed⟩ := good
      exact ⟨u ++ w j, by rw [List.length_append, len],
        fun x hx => by rw [execute_append, fixed x hx]⟩
    · obtain ⟨u, len, fixed⟩ := ok i
      obtain ⟨v, l, eq⟩ := each j old
      exact ⟨u ++ v, by rw [List.length_append, len, l, Nat.add_comm],
        fun x hx => by rw [execute_append, fixed x hx, eq x hx]⟩

variable [Finite X]

theorem independentWords_iff :
    E.IndependentWords D sense goal ↔ ∃ n, E.Neutral D n ∧ E.CellWords sense D goal n := by
  constructor
  · intro h
    choose w ok good using fun x : D => h x.val x.property
    obtain ⟨n, neutral, each⟩ := align w ok
    refine ⟨n, neutral, fun x hx => ?_⟩
    obtain ⟨v, len, eq⟩ := each ⟨x, hx⟩
    exact ⟨v, len, fun y hy same => by rw [eq y hy]; exact good ⟨x, hx⟩ y hy same⟩
  · rintro ⟨n, neutral, h⟩ x hx
    obtain ⟨w, len, ok⟩ := h x hx
    exact ⟨w, len.symm ▸ neutral, ok⟩

variable [Nonempty A]

/-- At neutral durations, *all* coupling between observation cells disappears.
The statement includes arbitrary relations between input and output. -/
theorem Restorable.neutral_iff (h : E.Restorable D) (sense : X → O) (goal : X → X → Prop) :
    (∃ n, E.Neutral D n ∧ (E.feedback sense).Can goal n id D) ↔
      E.IndependentWords D sense goal := by
  rw [independentWords_iff]
  refine ⟨fun ⟨_, free, ok⟩ => ⟨_, free, cellWords_of_can ok⟩, ?_⟩
  rintro ⟨n, free, works⟩
  obtain ⟨u, test⟩ := h.diagnostic sense
  exact ⟨_, free.add ⟨u, rfl, test.1⟩, test.run (test.dispatch works)⟩

variable (E sense)

/-- A goal required from the entire unknown state space can always be
tested at a neutral duration. Given a successful plan, prefix it by the
recovery part of a loop of sufficient length. The plan works whatever
that prefix does to its starting state. -/
theorem adaptive_iff_neutral (b : E.Mark) (G : Set X) :
    (E.adaptive sense).Can G ↔
      ∃ n, E.Neutral b.val n ∧ (E.feedback sense).Can (fun _ z => z ∈ G) n id b.val := by
  constructor
  · rw [adaptive_can_iff]
    rintro ⟨n, can⟩
    obtain ⟨p, good⟩ := (Plant.can_iff_plan ..).mp can
    obtain ⟨a⟩ := ‹Nonempty A›
    let v := List.replicate n a
    obtain ⟨r, undo⟩ := b.undo v
    have neutral : E.Neutral b.val (n + r.length) :=
      ⟨v ++ r, by simp [v], fun x hx => by rw [execute_append, undo x hx]⟩
    refine ⟨_, neutral, (Plant.can_iff_plan ..).mpr
      ⟨(blind r).attach fun _ => p, fun x _ => ?_⟩⟩
    rw [Plan.run_attach]
    exact good _ (Set.mem_univ _)
  · rintro ⟨n, _, can⟩
    exact (E.adaptive_mark_iff sense b G).mpr ⟨n, cellWords_of_can can⟩

/-- Exact reconstruction of the menu of all adaptive guarantees from
blind experiments on any one strongest blind guarantee. -/
theorem adaptive_iff_independent (b : E.Mark) (G : Set X) :
    (E.adaptive sense).Can G ↔ E.IndependentWords b.val sense (fun _ z => z ∈ G) :=
  (E.adaptive_iff_neutral sense b G).trans
    (((E.restorable_iff _).mpr ⟨b, Set.Subset.rfl⟩).neutral_iff _ _)

end Rati.Physics.EditAction
