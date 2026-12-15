import Rati.Physics.CalibrationRisk
import Rati.Physics.CalibrationProbe
import Rati.Physics.ConventionAlarm
import Mathlib.Tactic.NormNum

/-! Run with `lake env lean examples/SelfCalibration.lean` after building the library. -/

open Rati.Physics Rati.Physics.Calibration

namespace CalibrationExamples

-- Today's reading of the archive is 0000. Test every possible mismatch count.
def verdict (n : ℕ) :=
  check (Fin 4) (· ≤ 2) (fun _ => false) false (fun i => decide (i.val < n))

#eval (List.range 5).map verdict
#guard (List.range 5).map verdict =
  [(true, false), (true, false), (true, true), (false, true), (false, true)]

-- A record outside the assumed physics supports neither diagnosis.
#guard check (Fin 4) (· ≤ 1) (fun _ => false) false (fun i => decide (i.val < 2)) =
  (false, false)

abbrev Scene := Pattern (Fin 3)

example {M : Type} [Fintype M] (store : Scene → M)
    (works : Calibrates (atMost (Fin 3) 1) store) : 8 ≤ Fintype.card M :=
  tight_size (by simp) works

example : Calibrates (exactly (Fin 3) 1 (by simp)) parity :=
  parity_exact (by simp) _ _

-- Check every archive, current convention and new scene at the tight bound.
#guard ∀ x : Scene, ∀ old now : Bool, ∀ y : Scene,
  hammingDist (interpret old x) y ≤ 1 → majority (Fin 3) 1 x now y = (old ^^ now)
#guard ∀ x : Scene, ∀ old now : Bool, ∀ y : Scene,
  hammingDist (interpret old x) y = 1 → compareParity 1 (parity x) now y = (old ^^ now)

-- Use the diagnosis to restore the previous pulse reader's whole response table.
example (P : Stream.Triple.Drift.Code) :
    ∃ restore : Scene → Bool → Scene → Bool → Bool → ℚ, ∀ raw old now y,
      (atMost (Fin 3) 1).possible (interpret old raw) y →
      restore raw now y = P.flip old :=
  (restore_iff _ id P.flip).mpr (.inr ((atMost_iff _ _).mpr (by simp)))

-- An arbitrary baseline followed by a driven signal. With one bad sample,
-- three readings at each setting suffice, and losing one of the six matters.
def drive (i : Fin 6) : Bool := decide (3 ≤ i.val)
def short (i : Fin 5) : Bool := decide (3 ≤ i.val)

example : Calibrates (Probe.trace drive 1) id :=
  (Probe.trace_iff _ _).mpr (by decide +kernel)

example : ¬ Calibrates (Probe.trace short 1) id := by
  rw [Probe.trace_iff]
  decide +kernel

-- Archive says off. The first three signals are 000, the last three 101.
#guard Probe.diagnose drive 1 false false
  (fun i => decide (i.val = 3 ∨ i.val = 5)) = true

-- No single feature or pair of features has any bias. The joint law does.
def weight (x : Scene) : ℚ := if parity x then 1 / 16 else 3 / 16

set_option maxRecDepth 4096 in
def correlated : Law (Fin 3) where
  mass := weight
  nonneg x := by unfold weight; split <;> norm_num
  total := by decide +kernel

#guard ∀ i : Fin 3, (∑ x : Scene, if x i then weight x else 0) = 1 / 2
#guard ∀ i j : Fin 3, i ≠ j → ∀ a b : Bool,
  (∑ x : Scene, if x i = a ∧ x j = b then weight x else 0) = 1 / 4
#guard ∀ x : Scene, 0 < weight x
#guard ∀ x : Scene, correlated.choose x = if parity x then 1 else 0
#eval (correlated.risk correlated.choose false, correlated.risk correlated.choose true)
#guard correlated.overlap / 2 = 1 / 4
#guard correlated.mirror.overlap / 2 = 1 / 4

example (p : Scene → ℚ) :
    1 ≤ correlated.risk p false + correlated.mirror.risk p true :=
  (correlated.mirror_risk p).ge

end CalibrationExamples
