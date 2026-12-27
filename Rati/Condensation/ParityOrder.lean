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
  constructor
  · intro a
    constructor
    · rw [← Channel.simulates_zero,Channel.simulates_iff_deficiency,exact_radius]
      intro ε e
      filter_upwards [b,a _ e] with n l c i
      exact c.sampled l.1
    apply vanishing p k (b.mono fun _ l => l.2)
    intro ε e
    filter_upwards [b,a _ e] with n l c
    exact feasible_of_exact p c l.1
  rintro ⟨u,h⟩ ε e
  exact (exact_of_bit p K u).vanishing e _ (b.mono fun _ l => l.1) h

theorem exact_masks_order_iff {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    (α : ∀ n, Law (U n)) (β : ∀ n, Law (V n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ExactCodeOn (((square p).iid n).prod_fst ((α n).prod (β n)))
        (masked (words n read)) K (k n) (binaryRate p.p + ε)) ↔
      (bitChannel p).BlackwellDominates K ∧
        Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro a
    constructor
    · rw [← Channel.simulates_zero,Channel.simulates_iff_deficiency,exact_masked_radius p K α β]
      intro ε e
      filter_upwards [b,a _ e] with n l c i
      exact c.sampled l.1
    apply vanishing p k (b.mono fun _ l => l.2)
    intro ε e
    filter_upwards [b,a _ e] with n l c
    exact feasible_of_refine p c l.1 (fun _ _ _ j => congrArg Prod.fst j)
      (info_masked _ _ _ _).le
  intro a ε e
  filter_upwards [(exact_order_iff p K k b).mpr a _ e] with n c
  exact c.masked _ _

/-- Even allowing different posterior laws at different positions
does not extend the range of conditional independence. -/
theorem independence_order_iff :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Feasible p n (k n) (binaryRate p.p + ε)) ↔
      Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine ⟨Order.vanishing p k (b.mono fun _ l => l.2),fun h ε e => ?_⟩
  have c := (exact_order_iff p (bitChannel p) k b).mpr ⟨Channel.BlackwellDominates.refl _,h⟩
  filter_upwards [b,c _ e] with n l a
  exact feasible_of_exact p a l.1

end Rati.Condensation.NoisyParity.Words
