/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDiagonalBias

/-!
# Three records from two identical binary mask laws

Choose a bit and a distinguished mask face. Announce whether the first
reader has that report. If not, announce whether the second has it.
When the first one does, the second test can be skipped, kept, or
replaced by testing the opposite bit on the same face.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Priority.Diagonal TwoReader

abbrev Report := Bool × Bool

/-- The remaining choice of test on the marked row. -/
inductive Mode
  | priority
  | both
  | opposite
  deriving DecidableEq

/-- Same mask face, opposite bit. -/
def mate (i : Report) : Report := (!i.1,i.2)

theorem mate_ne (i : Report) : mate i ≠ i := by simp [mate,Prod.ext_iff]

/-- The test on the second report after the first succeeds. -/
def probe (i : Report) (m : Mode) (v : Report) : Bool :=
  match m with
  | .priority => false
  | .both => decide (v = i)
  | .opposite => decide (v = mate i)

/-- Send two bits, with at most three distinct values in priority mode. -/
def announce (i : Report) (m : Mode) (w : World Bool Bool) : Bool × Bool :=
  (decide (w.1 = i), if w.1 = i then probe i m w.2 else decide (w.2 = i))

theorem both_flags (i : Report) (w : World Bool Bool) :
    announce i .both w = (decide (w.1 = i),decide (w.2 = i)) := by
  simp [announce,probe]

def turn (b : Bool) (w : World Bool Bool) := if b then w.swap else w

/-- These partitions allow unused labels, arbitrary names and either
order of the readers. The law of the two masks must be the same. -/
def Form {E S : Type} (n : Noise) (μ : Law Bool) (proj : E → World Bool Bool) (s : E → S) :=
  ∃ i : Report, μ.p i.2 = bias n ∧ ∃ (m : Mode) (b : Bool),
    ∀ w z, s w = s z ↔ announce i m (turn b (proj w)) = announce i m (turn b (proj z))

theorem Form.deterministic {E S : Type} {n : Noise} {μ : Law Bool}
    {proj : E → World Bool Bool} {s : E → S} (a : Form n μ proj s) :
    Function.FactorsThrough s proj := by
  obtain ⟨_,_,_,_,same⟩ := a
  exact fun w z he => (same w z).mpr (by rw [he])

end Rati.Condensation.NoisyParity.Masks.Binary
