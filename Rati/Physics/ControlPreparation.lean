/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlLayout

/-!
# Which register settings can the local edits actually prepare?

Issue a fixed finite sequence of available edits before letting the
autonomous step run. The initial whole state is unknown. A reset word
prepares one state per invariant context. The settings obtained this way
are intrinsic to the edits, even if the register layout is ambiguous.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A M : Type} (E : EditAction X A)

/-- The sequence is chosen once, without knowing the underlying state. -/
def execute (w : List A) (x : X) := w.foldl E.move x

@[simp] theorem execute_append (u v : List A) (x : X) :
    E.execute (u ++ v) x = E.execute v (E.execute u x) := List.foldl_append

@[simp] theorem env_execute (w : List A) (x : X) : E.env (E.execute w x) = E.env x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact (ih (E.move x a)).trans (E.fixed x a)

/-- Achieve a postcondition from every hidden start. It may depend on
the initial context because that is preserved by every edit. -/
def Can (goal : Set X) : Prop := ∃ w, ∀ x, E.execute w x ∈ goal

/-- A setting is a whole section of the context map implemented by one
word, identified by the result in each context. -/
structure Setting where
  state : E.Context → X
  possible : ∃ w, ∀ x, E.execute w x = state (E.env x)

namespace Setting

variable {E} (r : E.Setting)

@[ext] theorem ext {p q : E.Setting} (h : ∀ s, p.state s = q.state s) : p = q := by
  cases p
  cases q
  cases funext h
  rfl

@[simp] theorem context (s : E.Context) : E.env (r.state s) = s := by
  obtain ⟨x, rfl⟩ := E.covers s
  obtain ⟨_, ok⟩ := r.possible
  rw [← ok, env_execute]

/-- All further local edits stay inside the preparable part. -/
def follow (w : List A) : E.Setting where
  state s := E.execute w (r.state s)
  possible := by
    obtain ⟨u, eq⟩ := r.possible
    exact ⟨u ++ w, fun x => by rw [execute_append, eq]⟩

end Setting

/-- A reset word need not erase any information about the surroundings. -/
def Reset (w : List A) : Prop :=
  ∀ x y, E.env x = E.env y → E.execute w x = E.execute w y

theorem reset_iff (w : List A) :
    E.Reset w ↔ ∃ r : E.Setting, ∀ x, E.execute w x = r.state (E.env x) := by
  constructor
  · intro ok
    choose rep hit using E.covers
    let r (s : E.Context) := E.execute w (rep s)
    have eq (x) : E.execute w x = r (E.env x) := ok x _ (hit _).symm
    exact ⟨⟨r, w, eq⟩, eq⟩
  · rintro ⟨r, eq⟩ x y same
    rw [eq, eq, same]

/-- If a single reset exists, any attainable guarantee can be achieved
by an actual preparation. Prepend that reset to a successful word. -/
theorem can_iff_setting [Nonempty E.Setting] (goal : Set X) :
    E.Can goal ↔ ∃ r : E.Setting, ∀ s, r.state s ∈ goal := by
  constructor
  · obtain ⟨r⟩ := ‹Nonempty E.Setting›
    exact fun ⟨w, ok⟩ => ⟨r.follow w, fun s => ok _⟩
  · rintro ⟨r, good⟩
    obtain ⟨w, pass⟩ := r.possible
    exact ⟨w, fun x => (pass x).symm ▸ good (E.env x)⟩

def Ready (x : X) : Prop := ∃ r : E.Setting, r.state (E.env x) = x

/-- Every set closed under edits and meeting each context contains
all the preparable states, including when some settings coincide locally. -/
theorem ready_subset (D : Set X) (meets : ∀ s, ∃ x ∈ D, E.env x = s)
    (closed : ∀ x ∈ D, ∀ a, E.move x a ∈ D) : {x | E.Ready x} ⊆ D := by
  rintro x ⟨r, hx⟩
  obtain ⟨y, hy, same⟩ := meets (E.env x)
  obtain ⟨w, eq⟩ := r.possible
  have stay (u : List A) (z) (hz : z ∈ D) : E.execute u z ∈ D := by
    induction u generalizing z with
    | nil => exact hz
    | cons a _ ih => exact ih _ (closed z hz a)
  have mem := stay w y hy
  rwa [eq, same, hx] at mem

theorem ready_closed (x : X) (h : E.Ready x) (a : A) : E.Ready (E.move x a) := by
  obtain ⟨r, eq⟩ := h
  refine ⟨r.follow [a], ?_⟩
  change E.move (r.state (E.env (E.move x a))) a = E.move x a
  rw [fixed, eq]

/-- Distinct preparable settings cannot coincide in even one context
if the action has a common register. -/
def Faithful : Prop := ∀ s : E.Context, Function.Injective (fun r : E.Setting => r.state s)

namespace Register

variable {E} (c : E.Register M)

theorem word (w : List A) (x y : X) (same : c.read x = c.read y) :
    c.read (E.execute w x) = c.read (E.execute w y) := by
  induction w generalizing x y with
  | nil => exact same
  | cons a _ ih => exact ih _ _ (c.stable _ _ same a)

/-- The words that prepare a state on every input are exactly the
words that erase all uncertainty about the local register. -/
theorem reset_iff (w : List A) :
    E.Reset w ↔ ∀ x y, c.read (E.execute w x) = c.read (E.execute w y) := by
  constructor
  · intro ok x y
    obtain ⟨z, eq⟩ := c.product.2 (c.read x, E.env y)
    exact (c.word w x z (congrArg Prod.fst eq).symm).trans
      (congrArg c.read (ok z y (congrArg Prod.snd eq)))
  · intro all x y same
    exact c.product.1 (Prod.ext (all x y)
      ((E.env_execute w x).trans (same.trans (E.env_execute w y).symm)))

theorem independent (r : E.Setting) (s t : E.Context) :
    c.read (r.state s) = c.read (r.state t) := by
  obtain ⟨x, rfl⟩ := E.covers s
  obtain ⟨y, rfl⟩ := E.covers t
  obtain ⟨w, eq⟩ := r.possible
  rw [← eq, ← eq]
  exact (c.reset_iff w).mp ((E.reset_iff w).mpr ⟨r, eq⟩) x y

include c in
theorem faithful : E.Faithful := by
  intro s p q eq
  refine Setting.ext fun t => c.product.1 (Prod.ext ?_ (by simp))
  exact (c.independent p t s).trans ((congrArg c.read eq).trans (c.independent q s t))

/-- The admissible initializations now follow from the physical edits. -/
def writable : Set M := {m | ∃ w, ∀ x, c.read (E.execute w x) = m}

theorem ready_iff (x : X) : E.Ready x ↔ c.read x ∈ c.writable := by
  constructor
  · rintro ⟨r, same⟩
    obtain ⟨w, eq⟩ := r.possible
    exact ⟨w, fun y => by rw [eq, c.independent r _ (E.env x), same]⟩
  · rintro ⟨w, eq⟩
    obtain ⟨r, first⟩ := (E.reset_iff w).mp
      ((c.reset_iff w).mpr fun u v => (eq u).trans (eq v).symm)
    exact ⟨r, c.product.1 (Prod.ext ((congrArg c.read (first x).symm).trans (eq x))
      (r.context _))⟩

end Register

theorem play_val {s : E.Context} (x : E.Fiber s) (w : List A) :
    (E.play x w).val = E.execute w x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons a _ ih => exact ih (E.localMove x a)

private theorem hit {s : E.Context} (x : E.Fiber s) (h : E.Ready x.val) :
    ∃ w, ∀ y : E.Fiber s, E.play y w = x := by
  obtain ⟨r, hx⟩ := h
  obtain ⟨w, eq⟩ := r.possible
  refine ⟨w, fun y => Subtype.ext ?_⟩
  rw [play_val, eq]
  exact (congrArg r.state (y.property.trans x.property.symm)).trans hx

/-- If every state is preparable, the only remaining obstruction to a
canonical layout is a collision of distinct settings in some context. -/
theorem canonical_iff_faithful [Nonempty X] (all : ∀ x, E.Ready x) :
    E.Canonical ↔ E.Faithful := by
  constructor
  · rintro ⟨⟨_, ⟨c⟩⟩, _⟩
    exact c.faithful
  · intro faith
    choose r hit using fun x => all x
    let c : E.Register E.Setting := {
      read := r
      bijective := by
        intro s
        constructor
        · intro x y same
          apply Subtype.ext
          change r x.val = r y.val at same
          exact (hit x.val).symm.trans (by
            rw [same]
            exact (congrArg (r y.val).state (x.property.trans y.property.symm)).trans (hit _))
        · intro p
          refine ⟨⟨p.state s, p.context s⟩, faith s ?_⟩
          have ok := hit (p.state s)
          rw [p.context] at ok
          exact ok
      stable := by
        intro x y same a
        have step (z : X) : r (E.move z a) = (r z).follow [a] := by
          apply faith (E.env z)
          change (r (E.move z a)).state _ = E.move ((r z).state _) a
          rw [hit, ← E.fixed z a, hit]
        rw [step, step, same] }
    have mobile : E.Mobile := by
      intro s x y
      obtain ⟨w, eq⟩ := E.hit y (all _)
      exact ⟨w, eq x⟩
    apply mobile.canonical_of_merging (E.register_iff.mp ⟨_, ⟨c⟩⟩)
    intro s x y
    obtain ⟨w, eq⟩ := E.hit x (all _)
    exact ⟨w, (eq x).trans (eq y).symm⟩

end Rati.Physics.EditAction
