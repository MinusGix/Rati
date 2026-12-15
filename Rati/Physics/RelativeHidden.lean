/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.RelativeCalibration
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin

/-!
# When the reader's state model is wrong

The proposed model treats each sensor label as a complete state. Actual
hardware can have a hidden state, an arbitrary initialization map and a
many-to-one sensor. How long do the two need to agree?
-/

@[expose] public section

namespace Rati.Physics.Relative

structure Device (A L H : Type) where
  reset : L → H
  sense : H → L
  step : H → A → H

variable {A L H S : Type}

namespace Device

variable (P : Device A L H) (W : World A L S)

def state (x : L) (a : A) (rest : List A) : H :=
  rest.foldl P.step (P.step (P.reset x) a)

def reading (x : L) (a : A) (rest : List A) : L := P.sense (P.state x a rest)

def Checks (n : ℕ) : Prop :=
  ∀ x a rest, rest.length + 1 ≤ n →
    P.reading x a rest = W.sensor (W.run (W.memory.symm x) (a :: rest))

theorem state_append (x : L) (a : A) (rest : List A) (b : A) :
    P.state x a (rest ++ [b]) = P.step (P.state x a rest) b := by
  simp [state]

/-- Shorten a run after its first action. No hidden state occurs twice
along a shortest path to the given target. -/
private theorem shorten [Fintype H] (x : L) (a : A) (rest : List A) :
    ∃ ys, ys.length < Fintype.card H ∧ P.state x a ys = P.state x a rest := by
  classical
  have found : ∃ n, ∃ ys : List A, ys.length = n ∧ P.state x a ys = P.state x a rest :=
    ⟨_, rest, rfl, rfl⟩
  let k := Nat.find found
  obtain ⟨ys, len, hit⟩ := Nat.find_spec found
  change ys.length = k at len
  let visit (i : Fin (k + 1)) := P.state x a (ys.take i.val)
  have distinct (i j : Fin (k + 1)) (lt : i < j) : visit i ≠ visit j := by
    intro eq
    let cut := ys.take i.val ++ ys.drop j.val
    have short : cut.length < k := by
      simp only [cut, List.length_append, List.length_take, List.length_drop]
      omega
    apply Nat.find_min found short
    refine ⟨cut, rfl, Eq.trans ?_ hit⟩
    change P.state x a (ys.take i.val) = P.state x a (ys.take j.val) at eq
    have h := congrArg (fun s => (ys.drop j.val).foldl P.step s) eq
    simpa only [state, ← List.foldl_append, List.take_append_drop] using h
  have inj : Function.Injective visit := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => distinct j i h eq.symm)
      (le_of_not_gt fun h => distinct i j h eq)
  refine ⟨ys, ?_, hit⟩
  have size := Fintype.card_le_of_injective visit inj
  rw [Fintype.card_fin] at size
  omega

/-- Agreement through N + 1 steps forces the proposed live update at
every hidden state that can occur after at least one action. -/
theorem update [Fintype H] (ok : P.Checks W (Fintype.card H + 1))
    (x : L) (a : A) (rest : List A) (b : A) :
    P.reading x a (rest ++ [b]) = W.live (P.reading x a rest) b := by
  obtain ⟨ys, short, eq⟩ := P.shorten x a rest
  have left : P.reading x a (rest ++ [b]) = P.reading x a (ys ++ [b]) := by
    simp only [reading, state_append, eq]
  have right : P.reading x a rest = P.reading x a ys := congrArg P.sense eq.symm
  rw [left, right, ok x a ys (by omega), ok x a (ys ++ [b]) (by simp; omega)]
  simp [World.run, World.live]

/-- A sufficient finite horizon, allowing completely aliased hidden states.
The bound counts actual device states, not the proposed label alphabet. -/
theorem verify [Fintype H] (ok : P.Checks W (Fintype.card H + 1)) (n : ℕ) :
    P.Checks W n := by
  intro x a rest len
  clear len
  induction rest using List.reverseRecOn with
  | nil => exact ok x a [] (by simp)
  | append_singleton rest b ih =>
    rw [P.update W ok, ih]
    simp [World.run, World.live]

theorem verify_bound [Fintype H] {N : ℕ} (size : Fintype.card H ≤ N)
    (ok : P.Checks W (N + 1)) (n : ℕ) : P.Checks W n :=
  P.verify W (fun x a rest len => ok x a rest (by omega)) n

end Device

namespace Delay

/-- A device that faithfully echoes its starting label for n actions.
Then the displayed polarity reverses. The counter is hidden. -/
def device (n : ℕ) : Device Unit Bool (Bool × Fin (n + 2)) where
  reset x := (x, 0)
  sense s := if s.2.val ≤ n then s.1 else !s.1
  step s _ := (s.1, ⟨min (s.2.val + 1) (n + 1), by omega⟩)

def steady : World Unit Bool Bool where
  memory := Equiv.refl _
  sensor := Equiv.refl _
  step x _ := x

private theorem timed (n : ℕ) (x : Bool) (rest : List Unit) :
    ((device n).state x () rest).1 = x ∧
    ((device n).state x () rest).2.val = min (rest.length + 1) (n + 1) := by
  induction rest using List.reverseRecOn with
  | nil => simp [Device.state, device]
  | append_singleton rest b ih =>
    rw [Device.state_append]
    simp only [device, List.length_append, List.length_singleton] at ih ⊢
    exact ⟨ih.1, by omega⟩

theorem reading (n : ℕ) (x : Bool) (rest : List Unit) :
    (device n).reading x () rest = if rest.length + 1 ≤ n then x else !x := by
  obtain ⟨a, b⟩ := timed n x rest
  unfold Device.reading
  change (if ((device n).state x () rest).2.val ≤ n then _ else _) = _
  rw [a, b]
  split_ifs <;> first | rfl | omega

theorem steady_reading (x : Bool) (rest : List Unit) :
    steady.sensor (steady.run (steady.memory.symm x) (() :: rest)) = x := by
  induction rest with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- No fixed horizon certifies this model across all finite hidden devices. -/
theorem first_failure (n : ℕ) :
    (device n).Checks steady n ∧ ¬ (device n).Checks steady (n + 1) := by
  constructor
  · rintro x ⟨⟩ rest le
    rw [reading, ite_eq_left le, steady_reading]
  · intro ok
    have h := ok false () (List.replicate n ()) (by simp)
    simp [reading, steady_reading] at h
    omega

/-- A query chooses the raw label and the remaining actions after the first.
The context is either the proposed model or a particular hidden delay. -/
def tests : Experiment (Bool × List Unit) (Option ℕ) Bool where
  run q
    | none => q.1
    | some n => (device n).reading q.1 () q.2

/-- Even an adaptive terminating series of reset experiments gives the
same conclusion on the steady model and some finite hidden counter. -/
theorem adaptive {R : Type} (plan : Experiment.Test (Bool × List Unit) Bool R) :
    ∃ n, tests.conduct none plan = tests.conduct (some n) plan := by
  obtain ⟨menu, determines⟩ := tests.conduct_determined plan
  let length (q : Bool × List Unit) := q.2.length + 1
  refine ⟨menu.sup length, determines _ _ ?_⟩
  intro q hq
  change q.1 = (device _).reading q.1 () q.2
  rw [reading, ite_eq_left (Finset.le_sup (f := length) hq)]

end Delay

end Rati.Physics.Relative
