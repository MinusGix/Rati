/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityExactMasks

/-!
# Attaining the optimal simulation radius on both sides

The allowed price is slightly above the limiting rate. Both errors
can be set at the limiting radius itself for every large block.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment Filter Channel

variable (n : Noise) {D : Type} [Fintype D] [Nonempty D]
    (K : Channel (Bool × Bool) D ℝ) {a : ℝ}

/-- The approximating experiment has the original target alphabet.
Every small subword realizes independent copies of this one channel. -/
theorem closest_exact :
    ∃ L : Channel (Bool × Bool) D ℝ, ExactAt (square n) read L (binaryRate n.p) ∧
      ∀ i, tvDist (K i) (L i) ≤ (bitChannel n).deficiency K := by
  obtain ⟨G,h⟩ := (best_simulation (bitChannel n) K).1
  refine ⟨_,exact_of_bit n (G.comp (bitChannel n)) ⟨G,rfl⟩,fun i => ?_⟩
  exact h i

theorem exact_radius :
    (bitChannel n).deficiency K ≤ a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      Code (square n) read K k (binaryRate n.p + ε) a a := by
  rw [← simulates_iff_deficiency,← region_iff_bit,region_iff_sharp]

theorem exact_masked_radius {U V : ℕ → Type} [∀ k, Fintype (U k)] [∀ k, Fintype (V k)]
    (α : ∀ k, Law (U k)) (β : ∀ k, Law (V k)) :
    (bitChannel n).deficiency K ≤ a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      CodeOn (((square n).iid k).prod_fst ((α k).prod (β k))) (masked (words k read)) K
        (binaryRate n.p + ε) a a := by
  rw [← simulates_iff_deficiency,← region_iff_bit,masked_iff_sharp α β]

end Rati.Condensation.NoisyParity.Words
