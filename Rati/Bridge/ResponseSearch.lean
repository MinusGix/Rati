/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.ProgramChoice
import Rati.Cartesian.PatternPhysics
import Rati.Modal.EffectiveDiagonal

/-!
# Two ways to inspect the response to a fixed move

The VM executes a delayed response function. The proof engine instead
gets a named specification of its eventual result. Both interfaces are
verified against the same two columns of the program game. Neither gives
the planner direct access to the opponent's identity.
-/

namespace Rati.Bridge.ProgramChoice.Deadline

open Rati.Cartesian Rati.Modal.Intensional Rati.LogicalInduction.Decision

/-- The response to a fixed move. True denotes cooperation. -/
def reply (w : Opponent) (x : Bool) : Bool :=
  match w with
  | .fair => x
  | .kind => true

def move (x : Bool) : ActionPD := if x then .C else .D

theorem reply_eq (w : Opponent) (x : Bool) :
    move (reply w x) = observe.run (move x) w := by
  cases w <;> cases x <;> rfl

/-! ## Bounded simulation -/

/-- In this restricted arena FairBot copies a *fixed* move. This is
not its behavior on arbitrary source code. -/
def responseCode (delay : ℕ) (w : Opponent) : Prog 1 :=
  .delay delay (match w with | .fair => .arg | .kind => .const true)

def simulate (fuel delay : ℕ) (w : Opponent) (x : Bool) : Option Bool :=
  eval (fun _ => responseCode delay w) fuel (responseCode delay w) x

/-- The VM charges a level even for the last `delay 0` instruction. -/
theorem simulate_eq (fuel delay : ℕ) (w : Opponent) (x : Bool) :
    simulate fuel delay w x =
      if delay + 2 ≤ fuel then some (reply w x) else none := by
  suffices h : ∀ (d f : ℕ) (world : WorldCode 1),
      eval world f (responseCode d w) x =
        if d + 2 ≤ f then some (reply w x) else none from h delay fuel _
  intro d
  induction d with
  | zero =>
    intro f world
    match f with
    | 0 | 1 => rfl
    | n + 2 => cases w <;> rfl
  | succ d ih =>
    intro f world
    cases f with
    | zero => rfl
    | succ n =>
      change eval world n (responseCode d w) x = _
      simp only [ih, Nat.succ_le_succ_iff]

/-! ## Bounded proof search -/

/-- Backward search using truth introduction, bounded necessitation and
folding of literal definitions by modus ponens. Unknown goals fail closed.
The bound is on proof cost in DiagProof. -/
def seek (budget : ℕ) (goal : DiagForm) : Bool :=
  match budget, goal with
  | _ + 1, .top => true
  | n + 1, .box k p => if k ≤ n then seek k p else false
  | n + 2, .fix sys i =>
    match sys i with
    | .lit p => seek n p
    | _ => false
  | _, _ => false
termination_by budget
decreasing_by all_goals omega

theorem seek_sound (budget : ℕ) (goal : DiagForm) (hit : seek budget goal = true) :
    DiagProof budget goal := by
  induction budget using Nat.strong_induction_on generalizing goal with
  | ind b ih =>
    unfold seek at hit
    split at hit
    · exact .mono (by omega) .topIntro
    · rename_i n k p
      split at hit
      · exact .mono (by omega) (.nec (ih k (by omega) p hit))
      · contradiction
    · rename_i n _ sys i
      split at hit
      · rename_i p hp
        have inner := ih n (by omega) p hit
        have step := DiagProof.fixIntro sys i
        rw [DiagForm.unfoldFix, hp, GuardedTmpl.inst] at step
        exact .mono (by omega) (.mp step inner)
      · contradiction
    · contradiction

/-- A name for the response. Unfolding exposes the specification without
running through the delay. FairBot asks for a proof of the fixed move. -/
def spec (w : Opponent) (x : Bool) : Fin 1 → GuardedTmpl 1 :=
  fun _ => .lit (match w with
    | .fair => .box 1 (if x then .top else .bot)
    | .kind => .top)

def claim (w : Opponent) (x : Bool) : DiagForm := .fix (spec w x) 0

theorem spec_correct (w : Opponent) (x : Bool) (v : ℕ → Prop) :
    (claim w x).eval v ↔ reply w x = true := by
  cases w with
  | kind => exact iff_of_true trivial rfl
  | fair =>
    cases x with
    | true => exact iff_of_true DiagProof.topIntro rfl
    | false => exact iff_of_false (DiagProof.consistent 1) Bool.false_ne_true

/-- Positive evidence for cooperation even against a defector. -/
def proveReply (budget : ℕ) (w : Opponent) : Bool := seek budget (claim w false)

theorem proveReply_eq (budget : ℕ) (w : Opponent) :
    proveReply budget w = true ↔ 3 ≤ budget ∧ reply w false = true := by
  constructor
  · intro hit
    have pf := seek_sound budget (claim w false) hit
    exact ⟨DiagProof.cost_ge_three_of_fix pf,
      (spec_correct w false _).mp (pf.sound (fun _ => True))⟩
  · rintro ⟨cost, yes⟩
    cases w with
    | fair => contradiction
    | kind =>
      obtain ⟨n, rfl⟩ : ∃ n, budget = n + 3 := ⟨budget - 3, by omega⟩
      unfold proveReply claim
      rw [seek]
      simp [spec, seek]

/-- Search is complete for this query even against the full Hilbert
system. No completeness claim is made for unrelated formulas. -/
theorem proveReply_iff (budget : ℕ) (w : Opponent) :
    proveReply budget w = true ↔ DiagProof budget (claim w false) := by
  refine ⟨seek_sound _ _, fun h => (proveReply_eq _ _).mpr ?_⟩
  exact ⟨DiagProof.cost_ge_three_of_fix h, (spec_correct w false _).mp (h.sound (fun _ => True))⟩

end Rati.Bridge.ProgramChoice.Deadline
