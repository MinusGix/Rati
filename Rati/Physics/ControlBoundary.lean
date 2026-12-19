/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMenu

/-!
# Internal control across a memory bottleneck

One installed circuit executes a specified prefix and then continues from
the *changed* plant. Limit only the number of distinct register values at the
boundary. The exact criterion combines what could have been written from the
past readings with what can still be achieved by feedback from each message.
-/

@[expose] public section

namespace Rati.Physics.Embedded

variable {I M O S A : Type} {t n : ℕ}

namespace Plan

def readings (P : Plant S O A) : {t : ℕ} → Plan O A t → S → List O
  | _, .done, _ => []
  | _, .step send next, s =>
    P.sense s :: (next (P.sense s)).readings P (P.advance s (send (P.sense s)))

/-- Update the register on a sequence of readings. -/
def remember (code : M → O → A × M) (m : M) (xs : List O) : M :=
  xs.foldl (fun r o => (code r o).2) m

private theorem memory_after (P : Plant S O A) (C : Circuit M O A) (s : S) (t k : ℕ) :
    remember C.tick (atTime P C s t).memory
      ((unroll C.tick k (atTime P C s t).memory).readings P (atTime P C s t).plant) =
        (atTime P C s (t + k)).memory := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [show t + (k + 1) = t + 1 + k by omega, ← ih (t + 1)]
    simp only [atTime_succ, Embedded.step, code_fixed, unroll, readings, remember, List.foldl_cons]

theorem memory_eq (P : Plant S O A) (C : Circuit M O A) (s : S) (t : ℕ) :
    (atTime P C s t).memory =
      remember C.tick C.initial ((unroll C.tick t C.initial).readings P s) := by
  simpa [install] using (memory_after P C s 0 t).symm

/-- Choose the suffix internally from the readings made during the prefix. -/
def attach : {t : ℕ} → Plan O A t → (List O → Plan O A n) → Plan O A (n + t)
  | _, .done, k => k []
  | _, .step send next, k => .step send (fun o => attach (next o) (fun r => k (o :: r)))

theorem unroll_attach (p : Plan O A t) (k : List O → Plan O A n) (a : A) :
    unroll (tick a) t ⟨n + t, p.attach k⟩ = p := by
  induction p generalizing k with
  | done => rfl
  | step send next ih =>
    rw [unroll, attach]
    exact congrArg (Plan.step send) (funext fun o => ih o (fun r => k (o :: r)))

private theorem remember_attach (P : Plant S O A) (p : Plan O A t)
    (k : List O → Plan O A n) (a : A) (s : S) :
    remember (tick a) ⟨n + t, p.attach k⟩ (p.readings P s) = ⟨n, k (p.readings P s)⟩ := by
  induction p generalizing k s with
  | done => rfl
  | step send next ih =>
    rw [attach, readings, remember, List.foldl_cons]
    exact ih (P.sense s) (fun r => k (P.sense s :: r)) _

/-- The interpreter discards the entire prefix at the boundary. -/
theorem memory_attach (P : Plant S O A) (p : Plan O A t)
    (k : List O → Plan O A n) (a : A) (s : S) :
    (atTime P ((p.attach k).circuit a) s t).memory = ⟨n, k (p.readings P s)⟩ := by
  rw [memory_eq]
  simp only [circuit, unroll_attach]
  exact remember_attach P p k a s

end Plan

namespace Plant

open ControlFactors

variable (P : Plant S O A) (p : Plan O A t) (start : I → S) (goal : I → S → Prop)

/-- One code table for the entire run. At time t the reached register values
must fit in M. The plant is not reset and is not charged to the register. -/
def Through (M : Type) (n : ℕ) : Prop :=
  ∃ (R : Type) (C : Circuit R O A) (repr : M → R),
    Plan.unroll C.tick t C.initial = p ∧
    (∀ i, (atTime P C (start i) t).memory ∈ Set.range repr) ∧
    ∀ i, goal i (atTime P C (start i) (t + n)).plant

/-- An exact separation between the past encoder and the future controls.
All feedback, both before and after the boundary, is generated in place. -/
theorem through_iff [Nonempty A] (M : Type) [Nonempty M] (n : ℕ) :
    P.Through p start goal M n ↔ ∃ msg : I → M,
      Function.FactorsThrough msg (p.readings P ∘ start) ∧
      ∀ m, P.Can goal n (p.run P ∘ start) {i | msg i = m} := by
  constructor
  · rintro ⟨R, C, repr, rfl, fits, ok⟩
    let msg (i) := Function.invFun repr (atTime P C (start i) t).memory
    refine ⟨msg, ?_, fun m => (P.can_iff_plan ..).mpr ⟨Plan.unroll C.tick n (repr m), ?_⟩⟩
    · intro i j same
      simp only [Function.comp_apply] at same
      simp only [msg, Plan.memory_eq, same]
    · intro i hi
      change msg i = m at hi
      have recover : repr m = (atTime P C (start i) t).memory := by
        rw [← hi]
        exact Function.invFun_eq (fits i)
      rw [Function.comp_apply, Plan.run_unroll, recover, Plan.continue_run]
      exact ok i
  · rintro ⟨msg, seen, viable⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨encode, eq⟩ := (Function.factorsThrough_iff _).mp seen
    choose suffix works using fun m => (P.can_iff_plan ..).mp (viable m)
    let k := suffix ∘ encode
    let C := (p.attach k).circuit a
    have first : Plan.unroll C.tick t C.initial = p := p.unroll_attach k a
    have saved (i) : (atTime P C (start i) t).memory = ⟨n, suffix (msg i)⟩ := by
      rw [eq]
      exact Plan.memory_attach P p k a _
    refine ⟨_, C, fun m => ⟨n, suffix m⟩, first, fun i => ⟨msg i, (saved i).symm⟩, ?_⟩
    intro i
    rw [← Plan.continue_run P C (start i) t n, saved, ← Plan.run_unroll P C (start i) t, first]
    change goal i ((Plan.unroll (Plan.tick a) n ⟨n, suffix (msg i)⟩).run P _)
    rw [Plan.unroll_tick]
    exact works _ i rfl

/-- The next n ticks give a hypergraph of mutually incompatible requests.
The result of each trial records whether its own goal was reached. -/
def BlocksMessage (n : ℕ) (U : Finset I) : Prop :=
  Conflict (P.menu n (p.run P ∘ start) goal) (fun _ => True) U

private theorem goal_iff (n : ℕ) (D : Set I) :
    Fits (P.menu n (p.run P ∘ start) goal) (fun _ => True) D ↔
      P.Can goal n (p.run P ∘ start) D := by
  rw [fits_menu]
  simp only [eq_iff_iff, iff_true]

/-- A record works exactly if it can be written from the actual transcript
and no minimal future obstruction receives a single message. -/
theorem through_iff_coloring [Finite A] [Nonempty A] (M : Type) [Nonempty M] (n : ℕ) :
    P.Through p start goal M n ↔ ∃ msg : I → M,
      Function.FactorsThrough msg (p.readings P ∘ start) ∧
      ∀ U, P.BlocksMessage p start goal n U → ∀ m, ¬ ∀ i ∈ U, msg i = m := by
  rw [through_iff]
  apply exists_congr
  intro msg
  apply and_congr_right
  intro _
  constructor
  · intro ok U edge m same
    exact edge.1 (((P.goal_iff p start goal n _).mpr (ok m)).restrict
      (fun i hi => same i hi))
  · intro color m
    rw [← goal_iff]
    by_contra fail
    obtain ⟨U, sub, edge⟩ :=
      (P.menu_finiteCharacter n (p.run P ∘ start) goal).conflict fail
    exact color U edge m (fun _ hi => sub hi)

end Plant
end Rati.Physics.Embedded
