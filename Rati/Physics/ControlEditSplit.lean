/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarked

/-!
# Which local edit sequences act independently?

A split of an edit system lets one combine any two word actions in a
single word with no deadline. It suffices to check each primitive edit,
its locality, and the ability to implement each of its two parts alone.
A reset forces every pair of admitted splits to satisfy interchange.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A : Type} (E : EditAction X A)

/-- Menu of the transformations one uniform edit sequence can implement. -/
def actions : ControlFamily X (List A) Unit := ⟨fun w _ => E.execute w⟩

/-- The same word implements both requested transformations in parallel
on the selected parts of all possible inputs. -/
def Mixes (d : X → X → X) (k u v : List A) : Prop :=
  ∀ x y, E.execute k (d x y) = d (E.execute u x) (E.execute v y)

variable {E} {d : X → X → X} {k u v : List A}

theorem Mixes.append {l s t : List A} (first : E.Mixes d k u v) (last : E.Mixes d l s t) :
    E.Mixes d (k ++ l) (u ++ s) (v ++ t) := by
  intro x y
  rw [execute_append, first, last, execute_append, execute_append]

theorem mixes (split : E.actions.Split d) (u v : List A) : ∃ k, E.Mixes d k u v := by
  obtain ⟨k, eq⟩ := split.merge_inputs u v
  exact ⟨k, eq ()⟩

variable (E d)

/-- Testing cuts of the entire unbounded word action reduces to locality
and separate realizability of the two parts of each generator. -/
theorem actions_split_iff :
    E.actions.Split d ↔
      (∀ x, d x x = x) ∧ (∀ x y z t, d (d x y) (d z t) = d x t) ∧
        ∀ a, (∀ x y, E.move (d x y) a = d (E.move x a) (E.move y a)) ∧
          (∃ k, E.Mixes d k [a] []) ∧ ∃ k, E.Mixes d k [] [a] := by
  constructor
  · intro h
    exact ⟨h.diag, h.rect, fun a => ⟨h.preserve [a] (), mixes h [a] [], mixes h [] [a]⟩⟩
  · rintro ⟨diag, rect, each⟩
    have preserve (w : List A) : E.Mixes d w w w := by
      induction w with
      | nil => exact fun _ _ => rfl
      | cons a w ih =>
        have one : E.Mixes d [a] [a] [a] := (each a).1
        exact one.append ih
    have left (w : List A) : ∃ k, E.Mixes d k w [] := by
      induction w with
      | nil => exact ⟨[], fun _ _ => rfl⟩
      | cons a w ih =>
        obtain ⟨i, first⟩ := (each a).2.1
        obtain ⟨j, last⟩ := ih
        exact ⟨_, first.append last⟩
    have right (w : List A) : ∃ k, E.Mixes d k [] w := by
      induction w with
      | nil => exact ⟨[], fun _ _ => rfl⟩
      | cons a w ih =>
        obtain ⟨i, first⟩ := (each a).2.2
        obtain ⟨j, last⟩ := ih
        exact ⟨_, first.append last⟩
    refine ⟨diag, rect, fun w _ => preserve w, fun u v => ?_⟩
    obtain ⟨i, a⟩ := left u
    obtain ⟨j, b⟩ := right v
    have ok : E.Mixes d (i ++ j) u v := by
      simpa only [List.append_nil, List.nil_append] using a.append b
    exact ⟨_, fun _ x => (congrArg (E.execute _) (diag x).symm).trans (ok x x)⟩

/-- Mix a reset with the empty word along one split. Each such partial
reset has to act locally for any other split, forcing interchange. -/
theorem actions_compatible (reset : ∃ u, ∀ x y, E.execute u x = E.execute u y) :
    E.actions.Compatible := by
  intro d hd e he x y z t
  obtain ⟨w, erase⟩ := reset
  let b := E.execute w x
  obtain ⟨l, hl⟩ := hd.merge [] w
  obtain ⟨r, hr⟩ := hd.merge w []
  have left (s) : E.actions.run l () s = d s b :=
    (hl () s).trans (congrArg (d s) (erase s x))
  have right (s) : E.actions.run r () s = d b s :=
    (hr () s).trans (congrArg (fun u => d u s) (erase s x))
  have L (s u) : d (e s u) b = e (d s b) (d u b) := by
    simp only [← left, he.preserve]
  have R (s u) : d b (e s u) = e (d b s) (d b u) := by
    simp only [← right, he.preserve]
  have fst (s u) : d (d s u) b = d s b := by
    simpa only [hd.diag] using hd.rect s u b b
  have snd (s u) : d b (d s u) = d b u := by
    simpa only [hd.diag] using hd.rect b b s u
  have a : d (e (d x z) (d y t)) b = d (e x y) b := by rw [L, fst, fst, L]
  have c : d b (e (d x z) (d y t)) = d b (e z t) := by rw [R, snd, snd, R]
  have eq := congrArg₂ d a c
  rw [hd.rect, hd.rect, hd.diag] at eq
  exact eq.symm

end Rati.Physics.EditAction
