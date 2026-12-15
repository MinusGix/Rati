import Rati.Physics.ConventionAlarm
import Mathlib.Tactic.NormNum

/-! Run with `lake env lean examples/ConventionDrift.lean` after building the library. -/

open Rati.Physics.Stream.Triple Rati.Physics.Stream.Triple.Drift

namespace DriftExamples

def relabeled := tuned 0 (by norm_num)
def calibrated := tuned (1 / 4) (by norm_num)

def worst (L : Word → ℚ) := max (cleanRisk L) (faultRisk L)

-- Same stable behavior, down to the conditional probability of overriding the last bit.
#guard ∀ i c a b, original.change 0 i c a b = relabeled.change 0 i c a b
#guard ∀ x : Word, original.risk 0 x = Modes.two.risk x
#guard ∀ x : Word, relabeled.risk 0 x = Modes.two.risk x

def compareAt (d : ℚ) :=
  (worst (original.risk d), worst (relabeled.risk d), worst (calibrated.risk d),
   worst ((Alarm.correct relabeled).risk d))

#eval compareAt (1 / 4)
#guard compareAt (1 / 4) = (7 / 16, 5 / 16, 2 / 7, 1 / 4)
#guard worst (original.risk (1 / 9)) = 1 / 3
#guard worst (relabeled.risk (1 / 3)) = 1 / 3
#guard ∀ x : Word, calibrated.risk (1 / 4) x = if x = clean (truth x) then 0 else 2 / 7

def low : Band := ⟨0, 1 / 10, by norm_num, by norm_num, by norm_num⟩
def high : Band := ⟨9 / 10, 1, by norm_num, by norm_num, by norm_num⟩
def crossing : Band := ⟨2 / 5, 3 / 5, by norm_num, by norm_num, by norm_num⟩

#eval [low, high, crossing].map fun B => value (radius B)
#guard value (radius low) = 5 / 19
#guard value (radius high) = 5 / 19
#guard value (radius crossing) = 1 / 3

example : ¬ ∃ P : Code, Robust crossing P (3 / 10) := by
  rw [robust_iff]
  norm_num [radius, crossing, value]

example : ∃ A : Alarm, ∀ d, crossing.lo ≤ d → d ≤ crossing.hi →
    ∀ x, A.risk d x ≤ 1 / 4 :=
  (Alarm.robust_iff crossing _).mpr le_rfl

-- An independent one-in-four flip chance at each tick of the delay.
def overTime := (List.range 5).map fun n => value (mismatch (1 / 4) n)
#eval overTime
#guard overTime = [1 / 4, 2 / 7, 4 / 13, 8 / 25, 16 / 49]

end DriftExamples
