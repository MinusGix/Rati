/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitDegree
import Rati.Condensation.IsolatedAlgebraic

/-!
# Algebraicity from one pair of inspections

Any transcendental transition probability already rules out
a literally free pair on every fixed finite source. The source
itself may contain arbitrary transcendental probabilities.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {κ : Law D}
    {x : Bool → E → X} {K : Channel E D ℝ} {n r : ℕ}

/-- No common part or source arithmetic needs to be supplied. -/
theorem ExactCode.algebraic (a : ExactCode μ x K n r 0) (l : 0 < n)
    (p : 2 ≤ r) (e : E) (d : D) : IsAlgebraic ℚ (K e d) := by
  obtain ⟨_,_,_,_,u,t,c⟩ := common_of_direct (a.zero_direct l (by omega))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  exact ((a.mono le_rfl p).row_event u t c e d).algebraic le_rfl

theorem Supplies.algebraic (a : Supplies μ κ n r) (l : 0 < n)
    (p : 2 ≤ r) (d : D) : IsAlgebraic ℚ (κ.p d) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  exact (a.isolated d).algebraic (by omega)

/-- A single transcendental atom caps self-copying at one inspection.
All the other probabilities can be arbitrary. -/
theorem finite_transcendental_copy_iff {e : E} (t : Transcendental ℚ (μ.p e)) (l : 2 ≤ n) :
    ExactCode μ (fun _ => id) (withTag μ id μ) n r 0 ↔ r ≤ 1 :=
  ⟨fun h => le_of_not_gt fun i => t ((tag_iff.mp h).algebraic (by omega) i e),
    fun h => (tag_iff.mpr (Supplies.one μ l)).mono le_rfl h⟩

end Rati.Condensation.TwoReader.Experiment
