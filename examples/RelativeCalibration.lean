import Rati.Physics.RelativeGoals
import Rati.Physics.RelativePrediction
import Rati.Physics.RelativeTrial
import Rati.Physics.RelativeHidden

/-! Run with `lake env lean examples/RelativeCalibration.lean` after building the library. -/

open Rati.Physics.Relative

namespace RelativeExamples

-- These worlds appear identical on every one-action trial. In the first,
-- the archive is inverted and the action toggles the physical state.
def toggle : World Unit Bool Bool :=
  ⟨Equiv.swap false true, Equiv.refl _, fun s _ => !s⟩

def renamed : World Unit Bool Bool :=
  ⟨Equiv.refl _, Equiv.swap false true, fun s _ => !s⟩

#guard ∀ x : Bool, toggle.data.first x () = Delay.steady.data.first x ()
#guard toggle.data.first false () = false
#guard toggle.data.second false () () = true
#guard Delay.steady.data.second false () () = false
#guard toggle.data.candidates.card = 1
#guard ∀ x : Bool, toggle.data.predict (toggle.data.first x) () [(), (), ()] = !x

-- Sensor labels now use the other convention, but both physical stories
-- predict the same outcome for every adaptive policy.
example {R : Type} (x : Bool) (plan : World.Policy Unit Bool R) :
    toggle.play (toggle.memory.symm x) plan = renamed.play (renamed.memory.symm x) plan := by
  apply World.play_eq
  exact congrArg₂ Data.mk (funext fun x => funext fun _ => by cases x <;> rfl)
    (funext fun x => funext fun _ => funext fun _ => by cases x <;> rfl)

example (y : Bool) : toggle.translate y = !y ∧ toggle.live y () = !y := by
  have h := toggle.binary_trial false () (by decide) y
  cases y <;> exact h

-- Two archive rows are identical. The dictionary remains ambiguous,
-- yet only two predictive states are needed for all three starting labels.
def merged : World Unit (Fin 3) (Fin 3) :=
  ⟨Equiv.refl _, Equiv.refl _, fun s _ => if s = 2 then 0 else 2⟩

#guard merged.data.candidates.card = 2
#guard merged.rows.card = 2
#guard ∀ p ∈ merged.data.candidates, p 2 = 2
#guard ∀ x : Fin 3, merged.data.predict (merged.data.first x) () [(), (), ()] =
  merged.sensor (merged.run (merged.memory.symm x) [(), (), (), ()])

-- A probe asks whether the current state has a given label. All rows
-- are distinct. Only the sensor labels 0 and 1 are ever seen.
def ask3 : World (Fin 3) (Fin 3) (Fin 3) :=
  ⟨Equiv.swap 0 2, Equiv.refl _, fun s a => if s = a then 1 else 0⟩

def ask4 : World (Fin 4) (Fin 4) (Fin 4) :=
  ⟨Equiv.refl _, Equiv.refl _, fun s a => if s = a then 1 else 0⟩

#guard ask3.data.candidates.card = 1
#guard ∀ p ∈ ask3.data.candidates, p 2 = 0
#guard ask4.rows.card = 4
#guard ask4.data.candidates.card = 2
#guard ∀ p ∈ ask4.data.candidates, p 0 = 0 ∧ p 1 = 1

-- No translation works. Every first response is zero, yet the second is one.
def impossible : Data Unit Bool := ⟨fun _ _ => false, fun _ _ _ => true⟩

#guard impossible.candidates.card = 0
#eval (toggle.data.candidates.card, merged.data.candidates.card, ask3.data.candidates.card,
  ask4.data.candidates.card, impossible.candidates.card)

-- A policy probes with 1 and returns the echo as its final command.
-- With archive label 1 this restores the original state in exactly one world.
def echo : World.Policy Bool Bool Bool := .act true fun y => .stop y

#guard Restore.direct.play (Restore.direct.memory.symm true) echo = true
#guard Restore.reversed.play (Restore.reversed.memory.symm true) echo = true
example : Restore.restores Restore.direct true echo := rfl
example : ¬ Restore.restores Restore.reversed true echo :=
  (Restore.opposite true echo).mp rfl

-- A hidden counter can also pass all short checks before surprising us.
def readings (n : ℕ) :=
  (List.range 6).map fun i => (Delay.device n).reading false () (List.replicate i ())

#eval readings 4
#guard readings 4 = [false, false, false, false, true, true]

end RelativeExamples
