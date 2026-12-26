/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.Control
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn

/-!
# Bounds for embedded control

A fixed horizon can be compiled to a register of bounded observation histories.
Conversely the number of cases needed to refute full-recall control can be
as large as the number of command words, even for a constant sensor.
-/

@[expose] public section

namespace Rati.Physics.Embedded

variable {O A S M N I : Type} {n : ℕ}

namespace Plan

/-- Storing the readings also implements a clock. -/
def History (O : Type) : ℕ → Type
  | 0 => Unit
  | t + 1 => Option (O × History O t)

instance historyFintype [Fintype O] (n : ℕ) : Fintype (History O n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Option (O × History O n)))

theorem history_size [Fintype O] (n : ℕ) :
    Fintype.card (History O (n + 1)) = Fintype.card O * Fintype.card (History O n) + 1 := by
  change Fintype.card (Option (O × History O n)) = _
  rw [Fintype.card_option, Fintype.card_prod]

/-- Specialize a plan to code. At a branch, remember the reading and
then run the continuation for that reading in the rest of the register. -/
def compile (fallback : A) : {n : ℕ} → Plan O A n → Circuit (History O n) O A
  | 0, .done => ⟨(), fun _ _ => (fallback, ())⟩
  | _ + 1, .step send next =>
    ⟨none, fun m o => match m with
      | none => (send o, some (o, (compile fallback (next o)).initial))
      | some (first, rest) =>
        ((compile fallback (next first)).tick rest o).map id (fun m' => some (first, m'))⟩

private theorem unroll_map (c : M → O → A × M) (d : N → O → A × N) (f : M → N)
    (h : ∀ m o, d (f m) o = (c m o).map id f) (n : ℕ) (m : M) :
    unroll d n (f m) = unroll c n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [unroll, unroll]
    simp only [h, Prod.map_fst, Prod.map_snd, id_eq, ih]

theorem unroll_compile (p : Plan O A n) (a : A) :
    unroll (p.compile a).tick n (p.compile a).initial = p := by
  induction p with
  | done => rfl
  | @step n send next ih =>
    rw [unroll]
    simp only [compile]
    refine congrArg (Plan.step (n := n) send) (funext fun o => ?_)
    let d := ((Plan.step send next).compile a).tick
    let c := (compile a (next o)).tick
    let f : History O n → History O (n + 1) := fun m => some (o, m)
    have mapped := unroll_map c d f (fun m o => by simp only [d, compile, f, c]) n
      (compile a (next o)).initial
    simpa only [d, compile, f] using mapped.trans (ih o)

theorem compile_run (P : Plant S O A) (p : Plan O A n) (a : A) (s : S) :
    (atTime P (p.compile a) s n).plant = p.run P s := by
  rw [← run_unroll, unroll_compile]

/-- Precommit to a word of commands. -/
def fixed : {n : ℕ} → (Fin n → A) → Plan O A n
  | 0, _ => .done
  | _ + 1, u => .step (fun _ => u 0) (fun _ => fixed (fun i => u i.succ))

/-- A blind plan has precisely one command word. -/
def word : {n : ℕ} → Plan Unit A n → Fin n → A
  | _, .done => Fin.elim0
  | _, .step send next => Fin.cons (send ()) (word (next ()))

theorem word_fixed (u : Fin n → A) : word (fixed u) = u := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    cases i using Fin.cases <;> simp [fixed, word, ih]

end Plan

/-- No search over larger memories can add an intervention at this horizon. -/
theorem Plant.can_iff_history (P : Plant S O A) [Nonempty A] (goal : I → S → Prop)
    (n : ℕ) (start : I → S) (D : Set I) :
    P.Can goal n start D ↔ ∃ C : Circuit (Plan.History O n) O A,
      ∀ i ∈ D, goal i (atTime P C (start i) n).plant := by
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨p, hp⟩ := (P.can_iff_plan ..).mp h
    exact ⟨p.compile a, fun i hi => by rw [Plan.compile_run]; exact hp i hi⟩
  · rintro ⟨C, h⟩
    exact (P.can_iff_circuit ..).mpr ⟨_, C, h⟩

namespace ForbiddenWord

/-- The hidden initial word is the only command sequence that fails. -/
def plant (A : Type) : Plant (List A × List A) Unit A :=
  ⟨fun _ => (), fun s a => (s.1, s.2 ++ [a])⟩

def start (i : Fin n → A) : List A × List A := (List.ofFn i, [])

def safe (_ : Fin n → A) (s : List A × List A) : Prop := s.1 ≠ s.2

theorem record (p : Plan Unit A n) (secret sent : List A) :
    p.run (plant A) (secret, sent) = (secret, sent ++ List.ofFn p.word) := by
  induction p generalizing sent with
  | done => simp [Plan.run]
  | step send next ih =>
    rw [Plan.run]
    change (next ()).run (plant A) (secret, sent ++ [send ()]) = _
    rw [ih]
    simp [Plan.word]

theorem can_iff (D : Set (Fin n → A)) :
    (plant A).Can safe n start D ↔ ∃ i, i ∉ D := by
  rw [Plant.can_iff_plan]
  have success (p : Plan Unit A n) (i : Fin n → A) :
      safe i (p.run (plant A) (start i)) ↔ i ≠ p.word := by
    simp [start, record, safe, List.ofFn_injective.eq_iff]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.word, fun h => (success p p.word).mp (hp _ h) rfl⟩
  · rintro ⟨i, hi⟩
    refine ⟨Plan.fixed i, fun j hj => (success _ _).mpr ?_⟩
    rw [Plan.word_fixed]
    exact fun eq => hi (eq ▸ hj)

/-- Every case is necessary. This attains the general obstruction bound. -/
theorem sharp [Fintype A] (D : Finset (Fin n → A)) :
    ¬ (plant A).Can (safe (n := n)) n start ↑D ↔
      D.card = Fintype.card A ^ n := by
  rw [can_iff, not_exists]
  simp only [not_not, Finset.mem_coe]
  have count : Fintype.card (Fin n → A) = Fintype.card A ^ n := by simp
  rw [← count, Finset.card_eq_iff_eq_univ]
  exact ⟨fun h => Finset.eq_univ_of_forall h, fun h i => h.symm ▸ Finset.mem_univ i⟩

end ForbiddenWord
end Rati.Physics.Embedded
