/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityExact
import Rati.Condensation.ExactRefinement

/-!
# Private masks and exact public experiments
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment

variable (n : Noise) {D : Type} [Fintype D] [Nonempty D] (K : Channel (Bool × Bool) D ℝ)

/-- Arbitrary independent private tapes, chosen separately at each
length. The target concerns the original pair at each named position. -/
theorem exact_masks_iff_bit {U V : ℕ → Type} [∀ k, Fintype (U k)] [∀ k, Fintype (V k)]
    (α : ∀ k, Law (U k)) (β : ∀ k, Law (V k)) :
    ExactOn (fun k => ((square n).iid k).prod_fst ((α k).prod (β k)))
        (fun k => masked (words k read)) K (binaryRate n.p) ↔
      (bitChannel n).BlackwellDominates K := by
  rw [← attainable_iff_bit]
  constructor
  · intro h
    exact attainable_iff.mpr (h.dominated (fun _ _ _ _ e => congrArg Prod.fst e)
      (fun _ => (info_masked _ _ _ _).le) (fun _ => masked_gain _ _ _ _))
  intro h
  exact ((exact_iff_attainable n K).mpr h).refine (fun _ _ _ _ e => congrArg Prod.fst e)
    (fun _ => (info_masked _ _ _ _).le)

/-- Exact subword attainability and the old single-position limit
are the same set for every finite choice of target alphabet. -/
theorem exact_tests :
    ∃ u : (Bool × Bool) → (Bool × Bool) → Bool → ℝ,
      (∀ i, (bitChannel n).optimum (u i) = 0) ∧
      ∀ {A : Type} [Fintype A] [Nonempty A] (M : Channel (Bool × Bool) A ℝ),
        ExactAt (square n) read M (binaryRate n.p) ↔ ∀ i, M.optimum (u i) ≤ 0 := by
  obtain ⟨g,c,h⟩ := attainable_tests n
  exact ⟨g,c,fun {_} _ _ L => (exact_iff_attainable n L).trans (h L)⟩

end Rati.Condensation.NoisyParity.Words
