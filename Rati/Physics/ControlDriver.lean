/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlProgram
import Mathlib.Data.Fintype.EquivFin

/-!
# Running preparations inside an autonomous system

One local transition table must issue the edits and relinquish control.
It receives the request only through the initial value of its own register
and has no clock or other input. A different kind of controller could use
feedback or keep editing forever. The exact state bound here is for the
blind, terminating protocol.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {K A X Y Q : Type}

/-- Each tick either issues one edit and advances the register, or
leaves the register fixed and lets the ordinary dynamics take over. -/
structure Driver (K A : Type) where
  issue : K → Option (A × K)

namespace Driver

variable (D : Driver K A)

def system (E : EditAction X A) (step : X → X) : ClosedSystem K X where
  step z := match D.issue z.1 with
    | some (a, j) => (j, E.move z.2 a)
    | none => (z.1, step z.2)

/-- The entire finite sequence, including the condition that it ends. -/
inductive Emits : K → List A → Prop
  | halt {k} : D.issue k = none → Emits k []
  | send {k j a w} : D.issue k = some (a, j) → Emits j w → Emits k (a :: w)

variable {D} {k : K} {u v w : List A}

theorem Emits.unique (h : D.Emits k u) (g : D.Emits k v) : u = v := by
  induction h generalizing v with
  | halt stop => cases g with
    | halt => rfl
    | send go => rw [stop] at go; contradiction
  | send go _ ih => cases g with
    | halt stop => rw [stop] at go; contradiction
    | send next tail =>
      rw [go] at next
      cases next
      rw [ih tail]

theorem Emits.suffix (h : D.Emits k w) (sub : v <:+ w) : ∃ j, D.Emits j v := by
  obtain ⟨l, rfl⟩ := sub
  induction l generalizing k with
  | nil => exact ⟨k, h⟩
  | cons _ _ ih =>
    rw [List.cons_append] at h
    cases h with
    | send _ rest => exact ih rest

/-- From release onward the projection of the single autonomous system
has exactly the prepared trajectory, at every time including zero. -/
theorem Emits.release (h : D.Emits k w) (E : EditAction X A) (step : X → X)
    (x : X) (n : ℕ) :
    (D.system E step).run (w.length + n) k x = history step (E.execute w x) n := by
  induction h generalizing x with
  | @halt k stop =>
    have eq : history (D.system E step).step (k, x) n = (k, history step x n) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [history_succ, ih, history_succ]
        simp [system, stop]
    simp only [ClosedSystem.run, List.length_nil, Nat.zero_add, eq]
    rfl
  | @send k j a w go _ ih =>
    rw [List.length_cons, Nat.succ_add, ClosedSystem.run, history, Function.iterate_succ_apply]
    have next : (D.system E step).step (k, x) = (j, E.move x a) := by simp [system, go]
    rw [next]
    exact ih (E.move x a)

/-- Install a table on any register containing an encoding of its states.
Unused states relinquish control immediately. -/
noncomputable def install {U : Type} (code : U ↪ K) (table : U → Option (A × U)) :
    Driver K A := by
  classical
  exact ⟨fun k => if h : ∃ u, code u = k then
      (table h.choose).map (fun p => (p.1, code p.2)) else none⟩

@[simp] theorem install_at {U : Type} (code : U ↪ K) (table : U → Option (A × U)) (u : U) :
    (install code table).issue (code u) = (table u).map (fun p => (p.1, code p.2)) := by
  classical
  have found : ∃ v, code v = code u := ⟨u, rfl⟩
  simp only [install, dite_eq_left found, code.injective found.choose_spec]

/-- All different remaining jobs, including the empty one whenever any
request exists. -/
def pool (words : Q → List A) : Set (List A) := {v | ∃ q, v <:+ words q}

variable {words : Q → List A}

theorem mem_pool (q : Q) : words q ∈ pool words := ⟨q, List.suffix_rfl⟩

theorem tail_mem_pool {a : A} (h : a :: w ∈ pool words) : w ∈ pool words := by
  obtain ⟨q, sub⟩ := h
  exact ⟨q, (List.suffix_cons a w).trans sub⟩

private def table (words : Q → List A) : pool words → Option (A × pool words)
  | ⟨[], _⟩ => none
  | ⟨a :: w, h⟩ => some (a, ⟨w, tail_mem_pool h⟩)

private theorem emits_of_code (code : pool words ↪ K) (w : List A) (h : w ∈ pool words) :
    (install code (table words)).Emits (code ⟨w, h⟩) w := by
  induction w with
  | nil => exact .halt (by rw [install_at]; rfl)
  | cons a w ih =>
    exact .send (by rw [install_at]; rfl) (ih (tail_mem_pool h))

/-- A single register suffices exactly when the union of suffixes fits.
Equal suffixes can share a state, distinct suffixes never can. -/
theorem schedule_iff (words : Q → List A) (K : Type) :
    (∃ (D : Driver K A) (boot : Q → K), ∀ q, D.Emits (boot q) (words q)) ↔
      Nonempty (pool words ↪ K) := by
  constructor
  · rintro ⟨D, boot, run⟩
    have avail (v : pool words) : ∃ j, D.Emits j v.val := by
      obtain ⟨q, sub⟩ := v.property
      exact (run q).suffix sub
    choose state ok using avail
    exact ⟨⟨state, fun u v same =>
      Subtype.ext ((ok u).unique (same.symm ▸ ok v))⟩⟩
  · rintro ⟨code⟩
    exact ⟨install code (table words), fun q => code ⟨_, mem_pool q⟩,
      fun q => emits_of_code code _ (mem_pool q)⟩

theorem pool_lower_bound [Fintype K] (h : Nonempty (pool words ↪ K))
    (s : Finset (List A)) (hs : ∀ v ∈ s, v ∈ pool words) : s.card ≤ Fintype.card K := by
  obtain ⟨f⟩ := h
  simpa using Fintype.card_le_of_embedding
    ((Set.embeddingOfSubset (s : Set (List A)) _ (fun {_} => hs _)).trans f)

theorem Emits.length_lt [Fintype K] (h : D.Emits k w) : w.length < Fintype.card K := by
  have avail (i : Fin (w.length + 1)) := h.suffix (List.drop_suffix i.val w)
  choose state ok using avail
  have inj : Function.Injective state := by
    intro i j eq
    have same := congrArg List.length ((ok i).unique (show D.Emits (state i) (w.drop j.val)
      from eq.symm ▸ ok j))
    simp only [List.length_drop] at same
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective _ inj

/-- A terminating program of length n needs n+1 internal states. The
extra state records that ordinary dynamics is running. -/
theorem emits_iff [Fintype K] (w : List A) :
    (∃ (D : Driver K A) (k : K), D.Emits k w) ↔ w.length < Fintype.card K := by
  refine ⟨fun ⟨_, _, h⟩ => h.length_lt, fun room => ?_⟩
  let words := fun _ : Unit => w
  have sub (v : pool words) : v.val <:+ w := by obtain ⟨_, h⟩ := v.property; exact h
  let code : pool words ↪ Fin (w.length + 1) :=
    ⟨fun v => ⟨v.val.length, Nat.lt_succ_of_le (sub v).length_le⟩, by
      intro v u eq
      have same : v.val.length = u.val.length := congrArg Fin.val eq
      exact Subtype.ext ((List.suffix_iff_eq_drop.mp (sub v)).trans
        (by rw [same]; exact (List.suffix_iff_eq_drop.mp (sub u)).symm))⟩
  obtain ⟨f⟩ : Nonempty (Fin (w.length + 1) ↪ K) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]
    exact room
  obtain ⟨D, boot, run⟩ := (schedule_iff words K).mpr ⟨code.trans f⟩
  exact ⟨D, boot (), run ()⟩

end Driver

variable (E : EditAction X A) (step : X → X) (read : X → Y)

/-- A local computation with one fixed table implements every requested
law after its own release time. Only its initial register may depend on
the request. All starts of the rest of the system must work. -/
def Installed (target : Q → Y → Y) (K : Type) : Prop :=
  ∃ (D : Driver K A) (boot : Q → K), ∀ q, ∃ w, D.Emits (boot q) w ∧
    ∀ x n, read ((D.system E step).run (w.length + n) (boot q) x) =
      history (target q) (read x) n

theorem installed_iff (target : Q → Y → Y) (K : Type) :
    E.Installed step read target K ↔
      ∃ words, (∀ q, E.Realizes step read (target q) (words q)) ∧
        Nonempty (Driver.pool words ↪ K) := by
  constructor
  · rintro ⟨D, boot, run⟩
    choose words emitted works using run
    refine ⟨words, fun q x n => ?_, (Driver.schedule_iff _ _).mp ⟨D, boot, emitted⟩⟩
    rw [← (emitted q).release E step]
    exact works q x n
  · rintro ⟨words, works, room⟩
    obtain ⟨D, boot, emitted⟩ := (Driver.schedule_iff _ _).mpr room
    refine ⟨D, boot, fun q => ⟨words q, emitted q, fun x n => ?_⟩⟩
    rw [(emitted q).release]
    exact works q x n

variable (target : Y → Y) (K : Type) [Fintype K]

theorem single_iff :
    E.Installed step read (fun _ : Unit => target) K ↔
      ∃ w, E.Realizes step read target w ∧ w.length < Fintype.card K := by
  constructor
  · rintro ⟨_, _, run⟩
    obtain ⟨w, emitted, works⟩ := run ()
    exact ⟨w, fun x n => by rw [← emitted.release E step]; exact works x n, emitted.length_lt⟩
  · rintro ⟨w, works, room⟩
    obtain ⟨D, k, emitted⟩ := (Driver.emits_iff w).mpr room
    exact ⟨D, fun _ => k, fun _ => ⟨w, emitted, fun x n => by
      rw [emitted.release]; exact works x n⟩⟩

/-- Finite search solves the exact bounded register problem for one law. -/
theorem installed_iff_program [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (alphabet : List A) (fixed : ∀ x a, read (E.move x a) = read x)
    (all : ∀ a, a ∈ alphabet) :
    E.Installed step read (fun _ : Unit => target) K ↔
      ∃ w, E.program? step read target alphabet = some w ∧ w.length < Fintype.card K := by
  rw [single_iff]
  constructor
  · rintro ⟨v, works, room⟩
    cases h : E.program? step read target alphabet with
    | none => exact ((E.program_none _ _ _ _ fixed all).mp h ⟨v, works⟩).elim
    | some w =>
      exact ⟨w, rfl, lt_of_le_of_lt ((E.program_some _ _ _ _ fixed all w h).2 v works) room⟩
  · rintro ⟨w, found, room⟩
    exact ⟨w, (E.program_some _ _ _ _ fixed all w found).1, room⟩

end Rati.Physics.EditAction
