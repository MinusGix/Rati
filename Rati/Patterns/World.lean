/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum

/-!
# Worlds with places, and where a rule sits in them

A world is a set of places, something at each place, and a law for the next moment. Nothing is
marked as an agent. To ask what would be better if some rule were different, we must say at which
places the rule is changed. This file says when that choice matters.
-/

@[expose] public section

namespace Rati.Patterns

variable {P C R : Type*}

/-- What will be at each place, given what is everywhere now. -/
abbrev Law (P C : Type*) := (P → C) → P → C

/-- Each place depends only on what is near it. -/
def Law.Local (L : Law P C) (near : P → Set P) : Prop :=
  ∀ x y p, (∀ q ∈ near p, x q = y q) → L x p = L y p

/-- The world after `t` steps. -/
def Law.run (L : Law P C) (t : ℕ) (x : P → C) : P → C := L^[t] x

theorem Law.run_succ (L : Law P C) (t : ℕ) (x : P → C) : L.run (t + 1) x = L (L.run t x) :=
  Function.iterate_succ_apply' L t x

/-- The places that can influence `p` in `t` steps. -/
def reach (near : P → Set P) : ℕ → P → Set P
  | 0, p => {p}
  | t + 1, p => ⋃ q ∈ near p, reach near t q

open Classical in
/-- The world in which the places in `A` follow `M` instead. -/
noncomputable def Law.change (L M : Law P C) (A : Set P) : Law P C :=
  fun x p => if p ∈ A then M x p else L x p

/-- What is at `p` after `t` steps depends only on the places that can reach it. Two starts that
differ only elsewhere cannot be told apart there. -/
theorem run_eq_of_reach {near : P → Set P} {L : Law P C} (hL : L.Local near) {x y : P → C} {t : ℕ}
    {p : P} (same : ∀ q ∈ reach near t p, x q = y q) : L.run t x p = L.run t y p := by
  induction t generalizing p with
  | zero => exact same p rfl
  | succ t ih =>
    simp only [Law.run_succ]
    exact hL _ _ _ fun q hq => ih fun r hr => same r (Set.mem_iUnion₂.mpr ⟨q, hq, hr⟩)

/-- Two ways of drawing the boundary give the same outcome at `p` if they differ only at places
too far away to matter in the time available. -/
theorem change_run_eq {near : P → Set P} {L M : Law P C} (hL : L.Local near) (hM : M.Local near)
    {A B : Set P} (x : P → C) {t : ℕ} {p : P}
    (same : ∀ s < t, ∀ q ∈ reach near s p, (q ∈ A ↔ q ∈ B)) :
    (L.change M A).run t x p = (L.change M B).run t x p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    have here : p ∈ A ↔ p ∈ B := same 0 (Nat.succ_pos t) p rfl
    have before : ∀ q ∈ near p, (L.change M A).run t x q = (L.change M B).run t x q :=
      fun q hq => ih fun s hs r hr =>
        same (s + 1) (Nat.succ_lt_succ hs) r (Set.mem_iUnion₂.mpr ⟨q, hq, hr⟩)
    simp only [Law.run_succ]
    by_cases h : p ∈ B
    · simp only [Law.change, h, here.mpr h, ite_true]
      exact hM _ _ _ before
    · simp only [Law.change, h, mt here.mp h, ite_false]
      exact hL _ _ _ before

/-- So the same rules are best under both, for any score that reads only such places. -/
theorem best_iff {near : P → Set P} {L : Law P C} {M : R → Law P C} (hL : L.Local near)
    (hM : ∀ r, (M r).Local near) {A B Z : Set P} (x : P → C) (t : ℕ)
    (score : (P → C) → ℚ) (reads : ∀ y z, (∀ p ∈ Z, y p = z p) → score y = score z)
    (same : ∀ p ∈ Z, ∀ s < t, ∀ q ∈ reach near s p, (q ∈ A ↔ q ∈ B)) (r : R) :
    (∀ r', score ((L.change (M r') A).run t x) ≤ score ((L.change (M r) A).run t x)) ↔
    (∀ r', score ((L.change (M r') B).run t x) ≤ score ((L.change (M r) B).run t x)) := by
  have eq (r) := reads _ _ fun p hp => change_run_eq hL (hM r) x (same p hp)
  simp only [eq]

/-! ## The law of the actual world does not settle it -/

/-- A Prisoner's Dilemma. `true` is to cooperate. -/
def pay (me you : Bool) : ℚ :=
  if you then (if me then 2 else 3) else (if me then 0 else 1)

/-- Two places, `true` and `false`, that both cooperate whatever happens. -/
def twins : Law Bool Bool := fun _ _ => true

/-- The rule of always playing `r`. -/
def always (r : Bool) : Law Bool Bool := fun _ _ => r

/-- What the first place gets when the rule at the places in `A` is changed to `r`. -/
noncomputable def twinPay (A : Set Bool) (r : Bool) : ℚ :=
  let y := (twins.change (always r) A).run 1 fun _ => true
  pay (y true) (y false)

/-- Cooperating leaves the very same law, wherever we say the rule sits. Yet if it sits in one
place the best rule is to defect, and if it sits in both the best rule is to cooperate. -/
theorem twins_disagree :
    twins.change (always true) {true} = twins ∧ twins.change (always true) Set.univ = twins ∧
    twinPay {true} true < twinPay {true} false ∧
    twinPay Set.univ false < twinPay Set.univ true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x p; simp [Law.change, twins, always]
  · funext x p; simp [Law.change, twins, always]
  all_goals norm_num [twinPay, Law.run, Law.change, twins, always, pay]

/-- A larger world that also contains the thing that writes the rule. It is wired to the places
in `A`, and all of it is ordinary state. -/
noncomputable def written (L : Law P C) (M : R → Law P C) (A : Set P) :
    R × (P → C) → R × (P → C) :=
  fun s => (s.1, L.change (M s.1) A s.2)

/-- Drawing the boundary at `A` is the same as writing something else in that world. So the
question "where does the rule sit?" becomes "what is the writer wired to?". -/
theorem written_run (L : Law P C) (M : R → Law P C) (A : Set P) (t : ℕ) (r : R) (x : P → C) :
    (written L M A)^[t] (r, x) = (r, (L.change (M r) A).run t x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, Law.run_succ]; rfl

/-- Suppose the writer wrote "cooperate". Wired to one twin or to both, everything that happens in
these two worlds is the same, the writer included. By `twins_disagree` the best thing to have
written is opposite in the two cases. Here the wiring is part of the law. See `note_tells` for a
world in which it is ordinary state. -/
theorem same_history (t : ℕ) (x : Bool → Bool) :
    (written twins always {true})^[t] (true, x) =
      (written twins always Set.univ)^[t] (true, x) := by
  rw [written_run, written_run, twins_disagree.1, twins_disagree.2.1]

/-- The twins again, with the wiring as ordinary state. The parts are the wiring (`true` when the
writer is wired to both twins), a note that copies it, what the writer wrote, and the twins. -/
noncomputable def noted (s : Bool × Bool × Bool × (Bool → Bool)) :
    Bool × Bool × Bool × (Bool → Bool) :=
  (s.1, s.1, written twins always (if s.1 then Set.univ else {true}) s.2.2)

/-- The twins still play the same forever in both cases, but now the note says which case it is.
So it is their *behavior* that does not reveal the wiring. -/
theorem note_tells (t : ℕ) (both note : Bool) (x : Bool → Bool) :
    noted^[t + 1] (both, note, true, x) = (both, both, true, fun _ => true) := by
  have one (note) (x : Bool → Bool) :
      noted (both, note, true, x) = (both, both, true, fun _ => true) := by
    cases both
    · simp only [noted, written, Bool.false_eq_true, ite_false, twins_disagree.1]; rfl
    · simp only [noted, written, ite_true, twins_disagree.2.1]; rfl
  induction t with
  | zero => exact one note x
  | succ t ih => rw [Function.iterate_succ_apply', ih, one]

end Rati.Patterns
