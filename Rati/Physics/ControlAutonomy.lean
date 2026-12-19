/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.Control
import Rati.Physics.EditDynamics

/-!
# When can feedback cross a boundary?

A local state is given by an equivalence relation on whole plant states.
It must suffice for predicting its own future under any one controller.
Besides the ordinary open-loop congruence there is exactly one further
condition. Wherever a later choice can affect this local state, the current
sensor reading must be determined by it. Otherwise a circuit can remember
the outside information and use it at the first opportunity.
-/

@[expose] public section

namespace Rati.Physics.Embedded

variable {S O A : Type}

namespace Plan

/-- Execute a prescribed word and then one further command. -/
def finish (a : A) : (w : List A) → Plan O A (w.length + 1)
  | [] => .step (fun _ => a) (fun _ => .done)
  | b :: w => .step (fun _ => b) (fun _ => finish a w)

theorem run_finish (P : Plant S O A) (a : A) (w : List A) (s : S) :
    (finish a w).run P s = P.advance (w.foldl P.advance s) a := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih (P.advance s b)

end Plan

namespace Plant

variable (P : Plant S O A) (r : Setoid S)

/-- After a common command the new local state depends only on the old one. -/
def OpenLoop : Prop := ∀ s t, r s t → ∀ a, r (P.advance s a) (P.advance t a)

/-- A choice can make a difference immediately or after some preparation.
Reachability here uses ordinary, non-adaptive command words. -/
def Live (s : S) : Prop :=
  ∃ (w : List A) (a b : A),
    ¬ r (P.advance (w.foldl P.advance s) a) (P.advance (w.foldl P.advance s) b)

/-- No information from outside the component arrives while it can still be used. -/
def LocalSensor : Prop := ∀ s t, r s t → P.Live r s → P.sense s = P.sense t

/-- Local predictions survive every embedded program of the indicated length. -/
def LocalAt (n : ℕ) : Prop :=
  ∀ (p : Plan O A n) (s t : S), r s t → r (p.run P s) (p.run P t)

def Autonomous : Prop := ∀ n, P.LocalAt r n

variable {P r} {s t : S} {n : ℕ}

theorem LocalAt.openLoop (h : P.LocalAt r 1) : P.OpenLoop r :=
  fun s t eq a => h (Plan.finish a []) s t eq

theorem OpenLoop.word (h : P.OpenLoop r) (eq : r s t) (w : List A) :
    r (w.foldl P.advance s) (w.foldl P.advance t) := by
  induction w generalizing s t with
  | nil => exact eq
  | cons a w ih => exact ih (h _ _ eq a)

theorem OpenLoop.live_of (h : P.OpenLoop r) (eq : r s t) (live : P.Live r s) : P.Live r t := by
  obtain ⟨w, a, b, ne⟩ := live
  have after := h.word eq w
  exact ⟨w, a, b, fun e =>
    ne (r.trans (h _ _ after a) (r.trans e (r.symm (h _ _ after b))))⟩

/-- Once the component has no choice ahead, even two different programs
agree on it, as long as they run for the same duration. -/
theorem OpenLoop.forced (h : P.OpenLoop r) (dead : ¬ P.Live r s) (eq : r s t)
    (p q : Plan O A n) : r (p.run P s) (q.run P t) := by
  induction p generalizing s t with
  | done => cases q; exact eq
  | step send next ih =>
    cases q with
    | step other rest =>
      let a := send (P.sense s)
      let b := other (P.sense t)
      have immediate : r (P.advance s a) (P.advance s b) := by
        by_contra ne
        exact dead ⟨[], a, b, ne⟩
      have still : ¬ P.Live r (P.advance s a) := by
        rintro ⟨w, c, d, diff⟩
        exact dead ⟨a :: w, c, d, diff⟩
      exact ih (P.sense s) still (r.trans immediate (h _ _ eq b)) (rest (P.sense t))

/-- Under an open-loop congruence, liveness is exactly the ability of
some two equal-duration plans to give different local results. -/
theorem OpenLoop.live_iff (h : P.OpenLoop r) (s : S) :
    P.Live r s ↔ ∃ n, ∃ p q : Plan O A n, ¬ r (p.run P s) (q.run P s) := by
  constructor
  · rintro ⟨w, a, b, ne⟩
    exact ⟨_, Plan.finish a w, Plan.finish b w, by rwa [Plan.run_finish, Plan.run_finish]⟩
  · rintro ⟨_, p, q, ne⟩
    by_contra dead
    exact ne (h.forced dead (r.refl s) p q)

/-- A sensor difference can be spent on the last command, after any word.
The two branches of the test start with the same prescribed preparation. -/
theorem LocalAt.reading {w : List A} (h : P.LocalAt r (w.length + 1))
    (eq : r s t) {a b : A}
    (diff : ¬ r (P.advance (w.foldl P.advance s) a) (P.advance (w.foldl P.advance s) b)) :
    P.sense s = P.sense t := by
  classical
  by_contra ne
  let choose (o : O) : Plan O A (w.length + 1) :=
    if o = P.sense t then Plan.finish b w else Plan.finish a w
  have mixed := h (Plan.select choose) s t eq
  have both := h (Plan.finish b w) s t eq
  simp only [Plan.run_select, choose, ite_eq_right ne, ↓reduceIte, Plan.run_finish] at mixed
  rw [Plan.run_finish, Plan.run_finish] at both
  exact diff (r.trans mixed (r.symm both))

/-- Full characterization from individual transitions and ordinary reachability.
The proof permits arbitrary alphabets, hidden states and register sizes. -/
theorem autonomous_iff (P : Plant S O A) (r : Setoid S) :
    P.Autonomous r ↔ P.OpenLoop r ∧ P.LocalSensor r := by
  constructor
  · intro h
    refine ⟨(h 1).openLoop, ?_⟩
    rintro s t eq ⟨w, a, b, diff⟩
    exact (h _).reading eq diff
  · rintro ⟨step, sensor⟩ n p
    induction p with
    | done => exact fun _ _ eq => eq
    | step send next ih =>
      intro s t eq
      by_cases live : P.Live r s
      · rw [Plan.run, Plan.run, ← sensor _ _ eq live]
        exact ih _ _ _ (step _ _ eq _)
      · exact step.forced live eq _ _

theorem Autonomous.sensor (h : P.Autonomous r) : P.LocalSensor r :=
  ((P.autonomous_iff r).mp h).2

/-- On a finite plant any failure occurs within one tick per physical state.
Shorten the preparation before the decisive command. -/
theorem autonomous_iff_bounded [Fintype S] (P : Plant S O A) (r : Setoid S) :
    P.Autonomous r ↔ ∀ n ≤ Fintype.card S, P.LocalAt r n := by
  refine ⟨fun h n _ => h n, fun h => (P.autonomous_iff r).mpr ⟨?_, ?_⟩⟩
  · intro s t eq a
    have pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s⟩
    exact (h 1 pos).openLoop s t eq a
  · rintro s t eq ⟨w, a, b, diff⟩
    obtain ⟨v, short, same⟩ := (EditFactors.stable_fold P.advance s).short_word w
    change v.foldl P.advance s = w.foldl P.advance s at same
    rw [← same] at diff
    exact (h _ short).reading eq diff

end Plant
end Rati.Physics.Embedded
