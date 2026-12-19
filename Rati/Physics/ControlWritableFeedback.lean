/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlWritable
public import Rati.Physics.ControlEffects

/-!
# Feedback from an autonomous part

When the sensor reading evolves autonomously under each edit, all its
uses by a finite-horizon circuit can be reduced to one word per initial
reading. If the sensor sees a fully writable part (or a function of one),
even adaptive circuits transport the remaining uncertainty bijectively.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X V O A : Type} (E : EditAction X A) (read : X → V)

/-- The same primitive edits, driven by the specified observation. -/
def feedback : Plant X V A := ⟨read, E.move⟩

variable {E read} {n : ℕ}

theorem fixed_word (w : List A) (len : w.length = n) :
    ∃ p : Plan V A n, p.run (E.feedback read) = E.execute w := by
  subst n
  induction w with
  | nil => exact ⟨.done, rfl⟩
  | cons a w ih =>
    obtain ⟨p, eq⟩ := ih
    exact ⟨.step (fun _ => a) (fun _ => p), funext fun s => congrFun eq (E.move s a)⟩

/-- One command sequence works on all starts with a given value, even
when the actual sensor reports less than that value. -/
theorem Stable.trace (stable : E.Stable read) (sense : V → O) (p : Plan O A n) (v : V) :
    ∃ w : List A, w.length = n ∧
      ∀ x, read x = v → p.run (E.feedback (sense ∘ read)) x = E.execute w x := by
  induction p generalizing v with
  | done => exact ⟨[], rfl, fun _ _ => rfl⟩
  | step send next ih =>
    let a := send (sense v)
    have existsNext : ∃ u, ∀ x, read x = v → read (E.move x a) = u := by
      by_cases hit : ∃ x, read x = v
      · obtain ⟨y, eq⟩ := hit
        exact ⟨_, fun x h => stable x y (h.trans eq.symm) a⟩
      · exact ⟨v, fun x h => (hit ⟨x, h⟩).elim⟩
    obtain ⟨u, fresh⟩ := existsNext
    obtain ⟨w, len, eq⟩ := ih (sense v) u
    refine ⟨a :: w, by simp [len], fun x hx => ?_⟩
    rw [Plan.run, show (E.feedback (sense ∘ read)).sense x = sense v from congrArg sense hx]
    exact eq _ (fresh _ hx)

/-- Exact test for a proposed physical transformation. No bound on controller
memory is imposed. The length constraint applies simultaneously to all cells. -/
theorem Stable.implements_iff (stable : E.Stable read) (f : X → X) :
    (E.feedback read).Implements n f ↔
      ∀ v, ∃ w : List A, w.length = n ∧ ∀ x, read x = v → E.execute w x = f x := by
  constructor
  · rintro ⟨p, rfl⟩ v
    obtain ⟨w, len, eq⟩ := stable.trace id p v
    exact ⟨w, len, fun x hx => (eq x hx).symm⟩
  · intro works
    have plan (v) : ∃ p : Plan V A n, ∀ x, read x = v → p.run (E.feedback read) x = f x := by
      obtain ⟨w, len, eq⟩ := works v
      obtain ⟨p, ok⟩ := fixed_word (E := E) (read := read) w len
      exact ⟨p, ok.symm ▸ eq⟩
    choose p valid using plan
    exact ⟨Plan.select p, funext fun x => (Plan.run_select _ _ _).trans (valid _ _ rfl)⟩

namespace WritablePart

variable (p : E.WritablePart read) {T : EditAction V A}
  (step : ∀ x a, read (E.move x a) = T.move (read x) a)
  (sense : V → O)

include p step

/-- The conclusion holds separately on each starting fiber and for
each particular feedback plan. -/
theorem feedback_bij [Nonempty X] (plan : Plan O A n) (v : V) :
    Set.BijOn (plan.run (E.feedback (sense ∘ read)))
      {x | read x = v} {x | read x = plan.run (T.feedback sense) v} := by
  induction plan generalizing v with
  | done => exact Set.bijOn_id _
  | step send next ih =>
    obtain ⟨x, rfl⟩ := p.onto v
    let a := send (sense (read x))
    have first := p.bij x a
    rw [step] at first
    refine ((ih (sense (read x)) _).comp first).congr ?_
    intro y hy
    change read y = read x at hy
    rw [Plan.run, show (E.feedback (sense ∘ read)).sense y = sense (read x) from
      congrArg sense hy]
    rfl

/-- All possible final physical states, from any initial restriction on
the writable value. The expression on the right uses only the readout
and the induced dynamics. -/
theorem feedback_image [Nonempty X] (plan : Plan O A n) (B : Set V) :
    plan.run (E.feedback (sense ∘ read)) '' (read ⁻¹' B) =
      read ⁻¹' (plan.run (T.feedback sense) '' B) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨read x, hx, ((p.feedback_bij step sense plan (read x)).mapsTo
      (x := x) rfl : read _ = _).symm⟩
  · rintro ⟨v, hv, eq⟩
    obtain ⟨x, hx, hit⟩ := (p.feedback_bij step sense plan v).surjOn (a := y) eq.symm
    exact ⟨x, show read x ∈ B by rw [show read x = v from hx]; exact hv, hit⟩

end WritablePart
end Rati.Physics.EditAction
