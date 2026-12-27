/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAttainable
import Rati.Condensation.QuantitativeRegion

/-!
# Every garbling of the reference bit, with finite rates

The permitted error going to the target is unchanged. A single
extra term at most a constant times one over the square root of
the word length suffices in the other direction.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment

variable (n : Noise) {D : Type} [Fintype D] [Nonempty D]
    (K : Channel (Bool × Bool) D ℝ) {a : ℝ}

theorem finite_iff_bit :
    (bitChannel n).deficiency K ≤ a ↔ ∀ k : ℕ, ∀ [NeZero k],
      Code (square n) read K k (binaryRate n.p + Experiment.penalty 4 (Fintype.card D) k / k) a
        (a + allowance 4 (Fintype.card D) k n.p) := by
  rw [← Channel.simulates_iff_deficiency,← region_iff_bit,
    quantitative_iff n.pos (minimum_cell n)]
  simp

theorem finite_masked_bit {U V : ℕ → Type} [∀ k, Fintype (U k)] [∀ k, Fintype (V k)]
    (α : ∀ k, Law (U k)) (β : ∀ k, Law (V k)) :
    (bitChannel n).deficiency K ≤ a ↔ ∀ k : ℕ, ∀ [NeZero k],
      CodeOn (((square n).iid k).prod_fst ((α k).prod (β k))) (masked (words k read)) K
        (binaryRate n.p + Experiment.penalty 4 (Fintype.card D) k / k) a
        (a + allowance 4 (Fintype.card D) k n.p) := by
  rw [← Channel.simulates_iff_deficiency,← region_iff_bit,
    quantitative_masks_iff α β n.pos (minimum_cell n)]
  simp

/-- At zero forward error a public observer obtains the
specified garbling exactly, even before taking limits. -/
theorem finite_readout (G : Channel Bool D ℝ) (k : ℕ) [NeZero k] :
    Code (square n) read (G.comp (bitChannel n)) k
      (binaryRate n.p + Experiment.penalty 4 (Fintype.card D) k / k) 0
      (allowance 4 (Fintype.card D) k n.p) := by
  have g : (bitChannel n).Simulates (G.comp (bitChannel n)) 0 :=
    Channel.simulates_zero.mpr ⟨G,rfl⟩
  simpa only [zero_add] using (finite_iff_bit n _).mp (Channel.simulates_iff_deficiency.mp g) k

end Rati.Condensation.NoisyParity.Words
