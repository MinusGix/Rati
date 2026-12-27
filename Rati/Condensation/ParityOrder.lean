/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderLimit

/-!
# Which subwords can see an exact product experiment at optimal price?

The iff is joint in the size sequence and the desired channel. Both
conditions survive independent private tapes of arbitrary finite sizes.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Words.Order Experiment Filter Topology

variable (p : Noise) {D : Type} [Fintype D] [Nonempty D] (K : Channel (Bool × Bool) D ℝ)
    (k : ℕ → ℕ)
    (b : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n)

include b

/-- The full message and the product experiment are exactly equivalent
on every nonempty subword through size k n. Only the price has slack. -/
theorem exact_order_iff :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ExactCode (square p) read K n (k n) (binaryRate p.p + ε)) ↔
      (bitChannel p).BlackwellDominates K ∧
        Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [← exact_iff_bit,exact_iff_dominated,← rate_eq]
  exact Experiment.order_iff k b (imperfect p)

theorem exact_masks_order_iff {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    (α : ∀ n, Law (U n)) (β : ∀ n, Law (V n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ExactCodeOn (((square p).iid n).prod_fst ((α n).prod (β n)))
        (masked (words n read)) K (k n) (binaryRate p.p + ε)) ↔
      (bitChannel p).BlackwellDominates K ∧
        Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [← exact_iff_bit,exact_iff_dominated,← rate_eq]
  exact Experiment.masked_order_iff k b (imperfect p) α β

/-- Even allowing different posterior laws at different positions
does not extend the range of conditional independence. -/
theorem independence_order_iff :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Feasible p n (k n) (binaryRate p.p + ε)) ↔
      Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [← rate_eq]
  exact (independent_orders k b).trans (or_iff_right (imperfect p))

end Rati.Condensation.NoisyParity.Words
