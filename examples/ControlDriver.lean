/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlDriverBounds

/-!
# A smallest shared controller must delay at least one request

Two requests, "always display zero" and "always display one". Each
separately has a unique shortest word of length three. Issuing both of
those words needs seven states. Two longer words fit in six states, and
that is optimal even allowing arbitrary delays.
-/

namespace Rati.Physics.DriverExample

open EditAction

abbrev Reg := Bool × Bool × Bool × Bool
abbrev State := Reg × Bool

def shift (r : Reg) (a : Bool) : Reg := (r.2.1, r.2.2.1, r.2.2.2, a)

def edits : EditAction State Bool := ⟨fun x a => (shift x.1 a, x.2)⟩

/-- Three identical trailing bits fix the display. A trailing 010
uses the oldest bit instead. All other patterns leave it alone. -/
def decode : Reg → Option Bool
  | (_, false, false, false) => some false
  | (_, true, true, true) => some true
  | (q, false, true, false) => some q
  | _ => none

def step (x : State) : State := (x.1, (decode x.1).getD x.2)
def target (q _ : Bool) := q

def solves (q : Bool) (w : List Bool) : Prop :=
  ∀ r : Reg, decode (w.foldl shift r) = some q

instance (q : Bool) (w : List Bool) : Decidable (solves q w) := by unfold solves; infer_instance

theorem realizes (q : Bool) (w : List Bool) :
    edits.Realizes step Prod.snd (target q) w ↔ solves q w := by
  have prep (v : List Bool) (r : Reg) (s : Bool) :
      edits.execute v (r, s) = (v.foldl shift r, s) := by
    induction v generalizing r with
    | nil => rfl
    | cons a v ih => exact ih (shift r a)
  constructor
  · intro works r
    have h := works (r, !q) 1
    rw [prep] at h
    change (decode (w.foldl shift r)).getD (!q) = q at h
    cases eq : decode (w.foldl shift r) with
    | none => simp [eq] at h
    | some b => rw [eq] at h; exact congrArg some h
  · rintro ok ⟨r, s⟩ n
    rw [prep]
    have out : history step (w.foldl shift r, s) n =
        (w.foldl shift r, history (target q) s n) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [history_succ, ih, history_succ]
        simp [step, ok r, target]
    rw [out]

def short (q : Bool) := [q, q, q]
def shared (q : Bool) := [q, false, true, false]

theorem shortest (q : Bool) (w : List Bool) (len : w.length ≤ 3) :
    edits.Realizes step Prod.snd (target q) w ↔ w = short q := by
  rw [realizes]
  match w with
  | [] => exact (by decide : ∀ b, solves b [] ↔ [] = short b) q
  | [a] => exact (by decide : ∀ b a, solves b [a] ↔ [a] = short b) q a
  | [a, c] => exact (by decide : ∀ b a c, solves b [a,c] ↔ [a,c] = short b) q a c
  | [a, c, d] =>
    exact (by decide : ∀ b a c d, solves b [a,c,d] ↔ [a,c,d] = short b) q a c d
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at len; omega

theorem shortest_works (q : Bool) : edits.Realizes step Prod.snd (target q) (short q) :=
  (shortest q _ (by simp [short])).mpr rfl

theorem longer_works (q : Bool) : edits.Realizes step Prod.snd (target q) (shared q) :=
  (realizes _ _).mpr ((by decide : ∀ b, solves b (shared b)) q)

theorem short_cost : Driver.slots short = 7 := by decide
theorem shared_cost : Driver.slots shared = 6 := by decide

theorem optimal (K : Type) [Fintype K] :
    edits.Installed step Prod.snd target K ↔ 6 ≤ Fintype.card K := by
  constructor
  · intro ok
    by_contra! small
    obtain ⟨words, works, room, bound⟩ := ok.budget
      (fun _ _ same => congrFun same false)
      (fun b => ⟨((b,b,b,b), b), rfl⟩)
    have eq : words = short := by
      funext q
      have le := bound q
      rw [Fintype.card_bool] at le
      exact (shortest q _ (by omega)).mp (works q)
    rw [eq, Driver.pool_iff_slots, short_cost] at room
    omega
  · intro enough
    rw [edits.installed_iff]
    exact ⟨shared, longer_works, (Driver.pool_iff_slots _).mpr (shared_cost.symm ▸ enough)⟩

theorem must_delay {words : Bool → List Bool}
    (works : ∀ q, edits.Realizes step Prod.snd (target q) (words q))
    (room : Nonempty (Driver.pool words ↪ Fin 6)) :
    ∃ q, 3 < (words q).length := by
  by_contra! quick
  have eq : words = short := funext fun q => (shortest q _ (quick q)).mp (works q)
  rw [eq, Driver.pool_iff_slots, short_cost, Fintype.card_fin] at room
  omega

end Rati.Physics.DriverExample
