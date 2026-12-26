/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlEffects

/-!
# Testing a change of implementation

An abstraction can forget states, relabel commands, or discard sensor detail.
If the concrete sensor determines the abstract sensor, it suffices to test
each raw abstract command at one tick. This simulates every closed-loop
intervention with no extra delay, by a program on the concrete interface.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A T U B I : Type} (P : Plant S O A) (Q : Plant T U B)

/-- P can realize each finite-time control of Q through the state map π. -/
def Simulates (π : S → T) : Prop :=
  ∀ n g, Q.Implements n g → ∃ f, P.Implements n f ∧ ∀ s, π (f s) = g (π s)

/-- It suffices to implement each elementary command on every hidden start.
The implementation is allowed to use the current concrete reading. -/
theorem simulates_iff (π : S → T) (decode : O → U)
    (reads : ∀ s, decode (P.sense s) = Q.sense (π s)) :
    P.Simulates Q π ↔ ∀ b, ∃ f, P.Implements 1 f ∧ ∀ s, π (f s) = Q.advance (π s) b := by
  refine ⟨fun h b => h 1 _ ⟨.step (fun _ => b) (fun _ => .done), rfl⟩, ?_⟩
  intro single
  have step (b : B) : ∃ send : O → A, ∀ s,
      π (P.advance s (send (P.sense s))) = Q.advance (π s) b := by
    obtain ⟨_, ⟨p, rfl⟩, ok⟩ := single b
    cases p with
    | step send next =>
      refine ⟨send, fun s => ?_⟩
      specialize ok s
      rw [Plan.run] at ok
      cases e : next (P.sense s)
      rw [e] at ok
      exact ok
  choose command works using step
  have translate {n} (p : Plan U B n) :
      ∃ q : Plan O A n, ∀ s, π (q.run P s) = p.run Q (π s) := by
    induction p with
    | done => exact ⟨.done, fun _ => rfl⟩
    | step send next ih =>
      choose suffix ok using ih
      refine ⟨.step (fun o => command (send (decode o)) o) (suffix ∘ decode), fun s => ?_⟩
      simp only [Plan.run, Function.comp_apply, ok, works, reads]
  rintro _ _ ⟨p, rfl⟩
  obtain ⟨q, ok⟩ := translate p
  exact ⟨_, ⟨q, rfl⟩, ok⟩

variable {P Q}

theorem Simulates.can {π : S → T} (h : P.Simulates Q π) (start : I → S)
    (goal : I → T → Prop) (n : ℕ) (D : Set I) (ok : Q.Can goal n (π ∘ start) D) :
    P.Can (fun i s => goal i (π s)) n start D := by
  obtain ⟨p, hp⟩ := (Q.can_iff_plan ..).mp ok
  obtain ⟨_, ⟨q, rfl⟩, eq⟩ := h n _ ⟨p, rfl⟩
  exact (P.can_iff_plan ..).mpr ⟨q, fun i hi => by
    rw [eq]
    exact hp i hi⟩

/-- Equality of all exact-time control menus up to a bijection of states. -/
def Equivalent (P : Plant S O A) (Q : Plant T U B) (e : S ≃ T) : Prop :=
  ∀ n f g, (∀ s, e (f s) = g (e s)) → (P.Implements n f ↔ Q.Implements n g)

namespace Equivalent

variable {e : S ≃ T}

theorem symm (h : P.Equivalent Q e) : Q.Equivalent P e.symm := by
  intro n g f eq
  refine (h n f g (fun s => ?_)).symm
  simpa using congrArg e (eq (e s)).symm

theorem of_simulates (fwd : P.Simulates Q e) (back : Q.Simulates P e.symm) :
    P.Equivalent Q e := by
  intro n f g eq
  constructor
  · intro haveF
    obtain ⟨u, valid, ok⟩ := back n f haveF
    have same : u = g := by
      funext y
      obtain ⟨s, rfl⟩ := e.surjective y
      simpa [eq] using congrArg e (ok (e s))
    exact same ▸ valid
  · intro haveG
    obtain ⟨u, valid, ok⟩ := fwd n g haveG
    have same : u = f := funext fun s => e.injective ((ok s).trans (eq s).symm)
    exact same ▸ valid

theorem forward (h : P.Equivalent Q e) {n : ℕ} {f : S → S} (ok : P.Implements n f) :
    Q.Implements n (fun t => e (f (e.symm t))) :=
  (h n f _ (fun _ => by simp)).mp ok

theorem simulates (h : P.Equivalent Q e) : P.Simulates Q e :=
  fun _ _ ok => ⟨_, h.symm.forward ok, fun _ => e.apply_symm_apply _⟩

theorem can_iff (h : P.Equivalent Q e) (start : I → S) (goal : I → T → Prop)
    (n : ℕ) (D : Set I) :
    P.Can (fun i s => goal i (e s)) n start D ↔ Q.Can goal n (e ∘ start) D := by
  refine ⟨?_, h.simulates.can start goal n D⟩
  have a := h.symm.simulates.can (e ∘ start) (fun i s => goal i (e s)) n D
  simpa [Function.comp_def] using a

end Equivalent
end Rati.Physics.Embedded.Plant
