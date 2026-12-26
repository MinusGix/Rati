/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlProbes

/-!
# Detecting release in the actual machine

Fix a closed law and a proposed local register. Say that memory is at
rest if its future behavior, under every possible input, is memoryless.
A physically changing redundant bit does not affect this test. Release
is the first visit to such a state along the actual unforced trajectory.

There is no designated command alphabet, edit phase or release signal.
This is a semantic convention for when to start observing a law. It
need not imply that the enclosed computation can detect that instant.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

variable {M S K Y : Type} (F : ClosedSystem M S)

/-- The transformation applied at the current memory. -/
def row (m : M) (x : S) := F.act x m

/-- Fixed memory in the minimal input/output machine. -/
def Rest (m : M) : Prop := ∀ x, F.probes.run (F.update m x) = F.probes.run m

theorem rest_iff_reduced (m : M) :
    F.Rest m ↔ ∀ x, F.reduced.update (F.remember m) x = F.remember m := by
  simp only [Rest, ← F.reduces.update, remember_eq]

/-- There is a single external law from this point on, even if the
inputs are arbitrarily changed between ticks. -/
theorem rest_iff (m : M) :
    F.Rest m ↔ ∀ w, F.row (F.after m w) = F.row m := by
  constructor
  · intro h w
    induction w with
    | nil => rfl
    | cons x w ih =>
      exact (funext ((F.probes_eq_iff ..).mp (h x) w)).trans ih
  · intro all x
    apply (F.probes_eq_iff ..).mpr
    exact fun w => congrFun ((all (x :: w)).trans (all w).symm)

theorem rest_iff_unique (m : M) :
    F.Rest m ↔ ∃! g : S → S, ∀ w, F.row (F.after m w) = g := by
  rw [rest_iff]
  exact ⟨fun h => ⟨_, h, fun _ ok => (ok []).symm⟩, fun ⟨_, ok, _⟩ w =>
    (ok w).trans (ok []).symm⟩

/-- First entry into a memoryless mode on the actual input path.
Different hidden starts may take different amounts of time. -/
def Release (m : M) (x : S) (t : ℕ) : Prop :=
  F.Rest (history F.step (m, x) t).1 ∧ ∀ u < t, ¬ F.Rest (history F.step (m, x) u).1

/-- A fixed initial register implements the requested dynamics. At
release the original exposed state must still be present. -/
def Delivers (read : S → Y) (m : M) (g : Y → Y) : Prop :=
  ∀ x, ∃ t, F.Release m x t ∧ ∀ n, read (F.run (t + n) m x) = history g (read x) n

def delivered (seeds : Set M) (read : S → Y) : Set (Y → Y) :=
  {g | ∃ m ∈ seeds, F.Delivers read m g}

variable {F} {m : M} {x : S} {t u : ℕ} {g : Y → Y} {read : S → Y}

theorem Rest.update (h : F.Rest m) (x : S) : F.Rest (F.update m x) := by
  intro y
  rw [F.congr_update (h x), h x, h y]

theorem Rest.run (h : F.Rest m) (x : S) (n : ℕ) :
    F.run n m x = history (F.row m) x n := by
  induction n generalizing m x with
  | zero => rfl
  | succ n ih =>
    change F.run n (F.update m x) (F.row m x) = history (F.row m) (F.row m x) n
    rw [ih (h.update x)]
    have same : F.row (F.update m x) = F.row m := (F.rest_iff _).mp h [x]
    rw [same]

theorem Rest.stays (h : F.Rest m) (x : S) (n : ℕ) :
    F.Rest (history F.step (m, x) n).1 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [history_succ]; exact ih.update _

theorem Rest.release (h : F.Rest m) (x : S) : F.Release m x 0 :=
  ⟨h, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

theorem Rest.delivers (h : F.Rest m) : F.Delivers id m (F.row m) :=
  fun x => ⟨0, h.release x, fun n => by rw [Nat.zero_add]; exact h.run x n⟩

theorem Release.unique (h : F.Release m x t) (k : F.Release m x u) : t = u := by
  rcases lt_trichotomy t u with lt | eq | gt
  · exact (k.2 _ lt h.1).elim
  · exact eq
  · exact (h.2 _ gt k.1).elim

theorem Release.since (h : F.Release m x t) :
    F.Rest (history F.step (m, x) u).1 ↔ t ≤ u := by
  refine ⟨fun hu => le_of_not_gt fun lt => h.2 u lt hu, fun le => ?_⟩
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [history, Nat.add_comm, Function.iterate_add_apply]
  exact h.1.stays _ v

theorem Release.after (h : F.Release m x t) (n : ℕ) :
    F.run (t + n) m x = history (F.row (history F.step (m, x) t).1) (F.run t m x) n := by
  rw [ClosedSystem.run, history, Nat.add_comm, Function.iterate_add_apply]
  exact h.1.run _ n

theorem Delivers.at_release (ok : F.Delivers read m g)
    (h : F.Release m x t) (n : ℕ) : read (F.run (t + n) m x) = history g (read x) n := by
  obtain ⟨u, hu, run⟩ := ok x
  rw [h.unique hu]
  exact run n

theorem Delivers.unique {f : Y → Y} (ok : F.Delivers read m f)
    (other : F.Delivers read m g) (onto : Function.Surjective read) : f = g := by
  funext y
  obtain ⟨s, rfl⟩ := onto y
  obtain ⟨_, h, run⟩ := ok s
  exact (run 1).symm.trans (other.at_release h 1)

namespace Reduction

variable {G : ClosedSystem K S} {q : M → K} (r : F.Reduction G q)
include r

theorem rest (m : M) : F.Rest m ↔ G.Rest (q m) := by
  simp only [Rest, r.probes, r.update]

theorem atTime (m : M) (x : S) (n : ℕ) :
    q (history F.step (m, x) n).1 = (history G.step (q m, x) n).1 := by
  induction n generalizing m x with
  | zero => rfl
  | succ n ih =>
    change q (history F.step (F.update m x, F.act x m) n).1 =
      (history G.step (G.update (q m) x, G.act x (q m)) n).1
    rw [ih, r.update, r.act]

theorem release (m : M) (x : S) (t : ℕ) :
    F.Release m x t ↔ G.Release (q m) x t := by
  simp only [Release, r.rest, r.atTime]

theorem delivers (read : S → Y) (m : M) (f : Y → Y) :
    F.Delivers read m f ↔ G.Delivers read (q m) f := by
  simp only [Delivers, r.release, r.run]

theorem delivered (seeds : Set M) (read : S → Y) :
    F.delivered seeds read = G.delivered (q '' seeds) read := by
  ext f
  simp only [ClosedSystem.delivered, Set.mem_ofPred_eq, Set.exists_mem_image, r.delivers]

end Reduction
end Rati.Physics.Embedded.ClosedSystem
