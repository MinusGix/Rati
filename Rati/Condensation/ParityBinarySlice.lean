/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryCheck
import Rati.Condensation.ParityDiagonal
import Rati.Condensation.ParityFlagTrialCheck

/-!
# Enclosing the common binary value on a noise interval

Use an affine trial bias at both readers. The cost and the saving over
silence are bounded with the same interpolation parameter.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Check Priority.Diagonal

/-- The two rates in the moving trial agree at each endpoint, hence also
at the actual unknown noise. -/
theorem diagonal_slice {s : Slice} {x y : ℚ}
    (ok : decide (s.p ∈ Ioo (0 : ℚ) 1 ∧ s.q ∈ Ioo (0 : ℚ) 1 ∧ s.θ ∈ Ico (0 : ℚ) 1) &&
      (Move.mk x y x y).test s.p s.q s.t s.u s.a s.b) : s.Valid value := by
  simp only [Move.test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b,c⟩,⟨⟨h,lo,hi⟩,l⟩,r⟩ := ok
  refine ⟨a,b,c,(testPair_valid h).band_of_trial ?_ ?_ (Costs.valid l) (Costs.valid r) ?_⟩
  · exact ⟨Rat.cast_pos.mpr lo,by exact_mod_cast hi⟩
  · rw [allowance_eq]
    push_cast
    exact le_rfl
  intro n u v m
  have g := m.interior (testPair_valid h).trial.first (testPair_valid h).trial.next
  exact Priority.Diagonal.lower n ⟨g.1.le,by linarith only [g.2]⟩

end Rati.Condensation.NoisyParity.Masks.Binary
