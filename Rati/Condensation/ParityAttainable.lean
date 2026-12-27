/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RefinedCode
import Rati.Condensation.ParityCoverRate

/-!
# All public experiments at the optimal parity rate

The entire set is the set of randomized postprocessings of one
binary experiment. The directed deficiency from that bit determines
the optimal simultaneous error in *both* directions.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment Filter

variable (n : Noise) {D : Type} [Fintype D] (K : Channel (Bool × Bool) D ℝ) {a : ℝ}

/-- A one-way simulation from the bit is the only obstruction,
including at positive error. -/
theorem region_iff_bit :
    Region (square n) read K (binaryRate n.p) a ↔ (bitChannel n).Simulates K a := by
  constructor
  · rintro ⟨F,B,i,j,ν,p,q,h,c,t⟩
    have : Nonempty B := ν.nonempty.map q
    have u := (bit_equivalent n h q ((tension_le_price _ h _).trans c)).1
    simpa only [zero_add] using (Channel.simulates_zero.mpr u).trans t
  intro t
  refine ⟨Triple,Bool,inferInstance,inferInstance,triple n,source,label,triple_push n,?_,t⟩
  rw [Experiment.price_eq read (triple_push n) label (fun _ _ e => e),triple_cost]

variable [Nonempty D]

/-- Every garbling can occur as the whole public experiment,
up to vanishing error, and nothing else can. -/
theorem attainable_iff_bit :
    Attainable (square n) read K (binaryRate n.p) ↔ (bitChannel n).BlackwellDominates K := by
  rw [attainable_iff,← region_zero,region_iff_bit,Channel.simulates_zero]

/-- Keep exactly the same criterion even with arbitrarily many
independent private masks. The tolerance is measured by the worst
row total variation, in both directions. -/
theorem masked_bit {U V : ℕ → Type} [∀ k, Fintype (U k)] [∀ k, Fintype (V k)]
    (α : ∀ k, Law (U k)) (β : ∀ k, Law (V k)) :
    (bitChannel n).deficiency K ≤ a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      CodeOn (((square n).iid k).prod_fst ((α k).prod (β k))) (masked (words k read)) K
        (binaryRate n.p + ε) (a + ε) (a + ε) := by
  rw [← Channel.simulates_iff_deficiency,← region_iff_bit,masked_iff α β]

/-- The same four binary decisions settle attainability for
every target alphabet. The bets have signed payoffs and already
incorporate their weights on the four states. -/
theorem attainable_tests :
    ∃ u : (Bool × Bool) → (Bool × Bool) → Bool → ℝ,
      (∀ i, (bitChannel n).optimum (u i) = 0) ∧
      ∀ {A : Type} [Fintype A] [Nonempty A] (M : Channel (Bool × Bool) A ℝ),
        Attainable (square n) read M (binaryRate n.p) ↔ ∀ i, M.optimum (u i) ≤ 0 := by
  obtain ⟨u,b,h⟩ := (bit_complete n).state_tests_iff
  exact ⟨u,b,fun M => (attainable_iff_bit n M).trans (h M)⟩

end Rati.Condensation.NoisyParity.Words
