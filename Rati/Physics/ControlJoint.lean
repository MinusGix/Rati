/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlProbes

/-!
# Recovering a product of the closed transition law

A split of the surroundings lifts to a split of the effective memory
exactly when it splits the probe responses. The lift is unique. It suffices
to vary the first or last input of a diagnostic sequence. The intervening
words need only distinguish inequivalent memories.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

variable {M S : Type} (F : ClosedSystem M S)

/-- The two replacements are respected by both outputs of every tick.
After regrouping the register and external coordinates by side, the entire
closed dynamics is a product. -/
structure JointSplit (d : S → S → S) (c : M → M → M) : Prop where
  diag : ∀ x, d x x = x
  rect : ∀ x y z w, d (d x y) (d z w) = d x w
  mem_diag : ∀ i, c i i = i
  mem_rect : ∀ i j k l, c (c i j) (c k l) = c i l
  update : ∀ i j x y, F.update (c i j) (d x y) = c (F.update i x) (F.update j y)
  act : ∀ i j x y, F.act (d x y) (c i j) = d (F.act x i) (F.act y j)

variable {F} {d : S → S → S} {c : M → M → M}

namespace JointSplit

variable (h : F.JointSplit d c)
include h

private theorem after_pair (i j : M) (p : List S) :
    F.after (c i j) p = c (F.after i p) (F.after j p) := by
  induction p generalizing i j with
  | nil => rfl
  | cons x p ih =>
    have eq := h.update i j x x
    rw [h.diag] at eq
    change F.after (F.update _ _) p = _
    rw [eq]
    exact ih _ _

private theorem last_pair (i j : M) (x y : S) (w : List S) :
    F.last (c i j) (d x y) w = d (F.last i x w) (F.last j y w) := by
  induction w generalizing i j x y with
  | nil => exact h.act i j x y
  | cons z w ih =>
    rw [last, h.update, last, last]
    simpa only [h.diag] using ih (F.update i x) (F.update j y) z z

theorem probe_pair (i j : M) (t : List S × List S) (x y : S) :
    F.probes.run (c i j) t (d x y) = d (F.probes.run i t x) (F.probes.run j t y) := by
  simp only [probes, h.after_pair, h.last_pair]

theorem probe_split : F.probes.Split d := by
  refine ⟨h.diag, h.rect, fun i t x y => ?_, fun i j => ⟨c i j, fun t x => ?_⟩⟩
  · simpa only [h.mem_diag] using h.probe_pair i i t x y
  · simpa only [h.diag] using h.probe_pair i j t x x

theorem run_pair (i j : M) (n : ℕ) (x y : S) :
    F.run n (c i j) (d x y) = d (F.run n i x) (F.run n j y) := by
  induction n generalizing i j x y with
  | zero => rfl
  | succ n ih =>
    change F.run n (F.update (c i j) (d x y)) (F.act (d x y) (c i j)) = _
    rw [h.update, h.act]
    exact ih _ _ _ _

theorem trajectory_split : (F.trajectories Set.univ).Split d := by
  refine ⟨h.diag, h.rect, fun i n x y => ?_, fun i j =>
    ⟨⟨c i.val j.val, trivial⟩, fun n s => ?_⟩⟩
  · simpa only [h.mem_diag, trajectories] using h.run_pair i.val i.val n x y
  · simpa only [h.diag, trajectories] using h.run_pair i.val j.val n s s

end JointSplit

variable (F) (W : Set (List S))

/-- Test the immediate effect, or prepend an input word to it, or
vary the first input and follow it with a word and a final observation. -/
def context : Option (W × Option S) → List S × List S
  | none => ([], [])
  | some (w, none) => (w.val, [])
  | some (w, some y) => ([], w.val ++ [y])

def tests : ControlFamily S M (Option (W × Option S)) :=
  ⟨fun m t => F.probes.run m (context W t)⟩

theorem test_update (m : M) (x : S) (w : W) (y : S) :
    (F.tests W).run m (some (w, some y)) x = F.act y (F.after (F.update m x) w.val) :=
  (F.shift m x (w.val, []) y).symm

theorem tests_of_probes (h : F.probes.Split d) : (F.tests W).Split d := by
  refine ⟨h.diag, h.rect, fun k t => h.preserve k (context W t), fun i j => ?_⟩
  obtain ⟨k, eq⟩ := h.merge i j
  exact ⟨k, fun t => eq (context W t)⟩

/-- A set of diagnostic histories distinguishes all memory values. -/
def Separates : Prop :=
  ∀ i j, (∀ w ∈ W, ∀ s, F.act s (F.after i w) = F.act s (F.after j w)) → i = j

variable {F W}

theorem Separates.injective (h : F.Separates W) : Function.Injective (F.tests W).run :=
  fun i j eq => h i j fun w hw s => congrFun (congrFun eq (some (⟨w, hw⟩, none))) s

/-- At an observable realization a split of these response tables yields
exactly one replacement of register contents commuting with the closed step. -/
theorem joint_iff (sep : F.Separates W) (d : S → S → S) :
    (F.tests W).Split d ↔ ∃! c, F.JointSplit d c := by
  refine ⟨fun h => ?_, fun ⟨_, ok, _⟩ => F.tests_of_probes W ok.probe_split⟩
  choose c mix using h.merge_inputs
  have eq (i j t s) : (F.tests W).run (c i j) t s =
      d ((F.tests W).run i t s) ((F.tests W).run j t s) := by
    simpa only [h.diag] using mix i j t s s
  refine ⟨c, ⟨h.diag, h.rect, ?_, ?_, ?_, fun i j => mix i j none⟩, ?_⟩
  · intro i
    exact sep.injective (funext fun t => funext fun s => by rw [eq, h.diag])
  · intro i j k l
    exact sep.injective (funext fun t => funext fun s => by rw [eq, eq, eq, eq, h.rect])
  · intro i j x y
    apply sep
    intro w hw s
    let z : W := ⟨w, hw⟩
    change F.act s (F.after (F.update (c i j) (d x y)) z.val) =
      (F.tests W).run (c (F.update i x) (F.update j y)) (some (z, none)) s
    rw [← F.test_update W, mix, F.test_update, F.test_update, eq]
    rfl
  · intro r ok
    refine funext fun i => funext fun j => sep.injective (funext fun t => funext fun s => ?_)
    rw [eq]
    simpa only [tests, ok.diag] using ok.probe_pair i j (context W t) s s

theorem Observable.probe_iff (obs : F.Observable) (d : S → S → S) :
    F.probes.Split d ↔ ∃! c, F.JointSplit d c := by
  have sep : F.Separates Set.univ := fun i j ok =>
    obs ((F.probes_eq_iff i j).mpr fun w => ok w trivial)
  exact ⟨fun h => (joint_iff sep d).mp (F.tests_of_probes _ h), fun ⟨_, h, _⟩ => h.probe_split⟩

variable (F)

/-- No observability hypothesis on the starting implementation. -/
theorem probe_iff_joint (d : S → S → S) :
    F.probes.Split d ↔ ∃! c, F.reduced.JointSplit d c :=
  (F.reduces.probe_split d).trans (F.reduced_observable.probe_iff d)

theorem trajectory_of_probes (h : F.probes.Split d) :
    (F.trajectories Set.univ).Split d := by
  obtain ⟨_, split, _⟩ := (F.probe_iff_joint d).mp h
  exact (F.reduces.trajectory_split d).mpr split.trajectory_split

/-- An arbitrary set of tests suffices as soon as it tells apart
observationally distinct memory values. -/
theorem probe_iff_tests (W : Set (List S))
    (enough : ∀ i j, (∀ w ∈ W, ∀ s, F.act s (F.after i w) = F.act s (F.after j w)) →
      F.probes.run i = F.probes.run j) (d : S → S → S) :
    F.probes.Split d ↔ (F.tests W).Split d := by
  have sep : F.reduced.Separates W := by
    intro i j
    obtain ⟨m, rfl⟩ := F.remember_surjective i
    obtain ⟨n, rfl⟩ := F.remember_surjective j
    intro h
    apply (F.remember_eq ..).mpr
    apply enough
    intro w hw s
    rw [F.reduces.act, F.reduces.act, F.reduces.after_eq, F.reduces.after_eq]
    exact h _ hw _
  rw [F.probe_iff_joint, ← joint_iff sep]
  exact (ControlFamily.split_iff_of_surjective (R := F.tests W)
    (U := F.reduced.tests W) F.remember
    F.remember_surjective (fun m => funext fun t =>
      congrFun (F.reduces.probes m) (context W t)) d).symm

/-- For m positive memory states the longest input experiment here
uses at most m ticks. Only one input position varies within each test. -/
theorem probe_iff_bounded [Fintype M] (d : S → S → S) :
    F.probes.Split d ↔ (F.tests {w | w.length < Fintype.card M - 1}).Split d :=
  F.probe_iff_tests _ (fun i j => (F.probes_eq_iff_bounded i j).mpr) d

end Rati.Physics.Embedded.ClosedSystem
