/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.Experiment
public import Mathlib.Logic.Equiv.Basic

/-!
# Relative calibration under unknown dynamics

Replay starts at a raw archive label. The sensor first reports after an
action. Each labeling is bijective, but both dictionaries and every
transition rule are unknown. A common renaming of hidden states is invisible.
-/

@[expose] public section

namespace Rati.Physics.Relative

/-- A is the action alphabet, L the labels on both devices, S the physical
states. No particular action is assumed to preserve the state. -/
structure World (A L S : Type) where
  memory : S ≃ L
  sensor : S ≃ L
  step : S → A → S

/-- All single-action and ordered two-action measurements, starting from
each memory label. The second table records only the final sensor reading. -/
structure Data (A L : Type) where
  first : L → A → L
  second : L → A → A → L

variable {A L S T : Type}

namespace Data

/-- Could the sensor label occur after some action? -/
def Seen (D : Data A L) (y : L) : Prop := ∃ x a, D.first x a = y

/-- A candidate translation takes sensor labels to archive labels. -/
def Fits (D : Data A L) (p : Equiv.Perm L) : Prop :=
  ∀ x a, D.first (p (D.first x a)) = D.second x a

end Data

namespace World

variable (W : World A L S)

/-- Translate a live sensor reading into the archive's alphabet. -/
def translate : Equiv.Perm L := W.sensor.symm.trans W.memory

/-- The actual transition table in sensor coordinates. -/
def live (y : L) (a : A) := W.sensor (W.step (W.sensor.symm y) a)

def data : Data A L where
  first x a := W.sensor (W.step (W.memory.symm x) a)
  second x a b := W.sensor (W.step (W.step (W.memory.symm x) a) b)

theorem translated (y : L) : W.data.first (W.translate y) = W.live y := by
  funext a
  simp [data, translate, live]

theorem second_eq (x : L) (a : A) :
    W.data.second x a = W.live (W.data.first x a) := by
  funext b
  simp [data, live]

theorem fits : W.data.Fits W.translate := by
  intro x a
  rw [translated, second_eq]

/-- Construct a candidate physics in sensor coordinates from the one-step
measurements alone. Any translation can absorb those measurements. -/
def realize (first : L → A → L) (p : Equiv.Perm L) : World A L L where
  memory := p
  sensor := Equiv.refl L
  step s a := first (p s) a

@[simp] theorem realize_translate (first : L → A → L) (p : Equiv.Perm L) :
    (realize first p).translate = p := by ext; rfl

@[simp] theorem realize_first (first : L → A → L) (p : Equiv.Perm L) :
    (realize first p).data.first = first := by
  funext x a
  simp [realize, data]

/-- This criterion works even for measurements supplied independently.
Failure for every permutation rules out the entire model class. -/
theorem realization_iff (D : Data A L) (p : Equiv.Perm L) :
    (∃ V : World A L L, V.data = D ∧ V.translate = p) ↔ D.Fits p := by
  constructor
  · rintro ⟨V, rfl, rfl⟩
    exact V.fits
  · intro h
    refine ⟨realize D.first p, ?_, realize_translate _ _⟩
    have second : (realize D.first p).data.second = D.second := by
      funext x a
      rw [← (realize D.first p).fits x a, realize_first, realize_translate, h]
    exact congrArg₂ Data.mk (realize_first _ _) second

/-- Run actions in the physical state space, observing only at the end. -/
def run (s : S) (actions : List A) : S := actions.foldl W.step s

def experiments : Experiment (L × A × List A) (World A L S) L :=
  ⟨fun (x, a, rest) V => V.sensor (V.run (V.memory.symm x) (a :: rest))⟩

theorem live_seen (y : L) (a : A) : W.data.Seen (W.live y a) :=
  ⟨W.translate y, a, by rw [translated]⟩

/-- Only reachable rows of the live transition table are measured. -/
theorem live_eq {V : World A L T} (same : W.data = V.data) {y : L}
    (seen : W.data.Seen y) : W.live y = V.live y := by
  obtain ⟨x, a, rfl⟩ := seen
  rw [← second_eq, same, second_eq]

/-- Related states give the same next observations under every action. -/
def Related (V : World A L T) (s : S) (t : T) : Prop :=
  ∀ a, W.sensor (W.step s a) = V.sensor (V.step t a)

theorem initially_related {V : World A L T} (same : W.data = V.data) (x : L) :
    W.Related V (W.memory.symm x) (V.memory.symm x) := by
  intro a
  change W.data.first x a = V.data.first x a
  rw [same]

theorem still_related {V : World A L T} (same : W.data = V.data)
    {s : S} {t : T} (h : W.Related V s t) (a : A) :
    W.Related V (W.step s a) (V.step t a) := by
  have seen : W.data.Seen (W.sensor (W.step s a)) :=
    ⟨W.memory s, a, by simp [data]⟩
  intro b
  calc
    _ = W.live (W.sensor (W.step s a)) b := by simp [live]
    _ = V.live (V.sensor (V.step t a)) b := by rw [W.live_eq same seen, h a]
    _ = _ := by simp [live]

private theorem continue_eq {V : World A L T} (same : W.data = V.data)
    (actions : List A) {s : S} {t : T} (h : W.Related V s t) (a : A) :
    W.sensor (W.run s (a :: actions)) = V.sensor (V.run t (a :: actions)) := by
  induction actions generalizing s t a with
  | nil => exact h a
  | cons b rest ih => exact ih (W.still_related same h a) b

/-- All longer reset experiments follow from the first two tables. -/
theorem experiments_iff (V : World A L S) :
    experiments.response W = experiments.response V ↔ W.data = V.data := by
  constructor
  · intro h
    have f : W.data.first = V.data.first := by
      funext x a
      exact congrFun h (x, a, [])
    have g : W.data.second = V.data.second := by
      funext x a b
      exact congrFun h (x, a, [b])
    exact congrArg₂ Data.mk f g
  · intro h
    funext ⟨x, a, rest⟩
    exact W.continue_eq h rest (W.initially_related h x) a

/-- A policy can choose a later action after seeing the live reading. -/
inductive Policy (A L R : Type) where
  | stop (result : R)
  | act (a : A) (next : L → Policy A L R)

def play {R : Type} (s : S) : Policy A L R → R
  | .stop r => r
  | .act a next => play (W.step s a) (next (W.sensor (W.step s a)))

/-- Even within-run feedback cannot uncover a third independent table. -/
theorem play_eq {R : Type} {V : World A L T} (same : W.data = V.data)
    (x : L) (plan : Policy A L R) :
    W.play (W.memory.symm x) plan = V.play (V.memory.symm x) plan := by
  suffices go : ∀ (s : S) (t : T), W.Related V s t → W.play s plan = V.play t plan from
    go _ _ (W.initially_related same x)
  induction plan with
  | stop => intros; rfl
  | act a next ih =>
    intro s t h
    rw [play, play, h a]
    exact ih _ _ _ (W.still_related same h a)

end World

end Rati.Physics.Relative
