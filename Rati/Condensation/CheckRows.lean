/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RationalCounts
import Rati.Condensation.FactRows
import Rati.Condensation.RationalZero

/-!
# Exact decision and denominator tests on rational channels
-/

namespace Rati.Condensation.Weights
open Real Set Rati.Learning

open Function TwoReader TwoReader.Experiment Law
variable {E X D : Type} [Fintype E] [Fintype D]

/-- Interpret an input table as a real channel without changing its entries. -/
noncomputable def asReal (K : Channel E D ℚ) : Channel E D ℝ :=
  ⟨fun e => ⟨fun d => (K e d : ℝ),fun d => Rat.cast_nonneg.mpr ((K e).nonneg d),
    by rw [← Rat.cast_sum,(K e).sum_eq_one,Rat.cast_one]⟩⟩

def rowDen (K : Channel E D ℚ) := commonDen (fun i : E × D => K i.1 i.2)

theorem rowDen_pos (K : Channel E D ℚ) : 0 < rowDen K := commonDen_pos _

theorem rowDen_iff (K : Channel E D ℚ) {N : ℕ} :
    (∀ e, HasDenominator N (asReal K e)) ↔ rowDen K ∣ N := by
  rw [rowDen,← commonDen_iff (f := fun i : E × D => asReal K i.1 i.2)
    (fun i => (asReal K i.1).nonneg _) (fun _ => rfl)]
  exact ⟨fun h i => h i.1 i.2,fun h a b => h (a,b)⟩

/-- Only the prime support of the denominator matters. -/
def compatible (M : ℕ) (K : Channel E D ℚ) : Bool :=
  decide ((rowDen K).primeFactors ⊆ M.primeFactors)

theorem compatible_iff {M : ℕ} (l : 0 < M) (K : Channel E D ℚ) :
    compatible M K ↔ RowPowers M (asReal K) := by
  simp only [compatible,decide_eq_true_eq,RowPowers,rowDen_iff]
  exact (Nat.exists_dvd_pow_iff (rowDen_pos K).ne' l.ne').symm

variable [DecidableEq E] [DecidableEq X] (t : Weights E) (x : Bool → E → X)

/-- Retain the component and carry no extra information. -/
def exactRows (K : Channel E D ℚ) : Bool :=
  let j := component x Finset.univ
  decide (∀ a b d, (j a = j b → K a d = K b d) ∧ (0 < K a d → 0 < K b d → j a = j b))

theorem exactRows_iff (K : Channel E D ℚ) :
    exactRows x K ↔ FactRows (part x Finset.univ) (asReal K) := by
  simp [exactRows,FactRows,component_eq,asReal]

variable [Nonempty E]

theorem direct_test_iff (K : Channel E D ℚ) :
    t.failures x = ∅ ∧ exactRows x K ↔ directPrice t.law x (asReal K) = 0 := by
  rw [direct_rows_iff,t.failures_empty_iff,exactRows_iff]

end Rati.Condensation.Weights
