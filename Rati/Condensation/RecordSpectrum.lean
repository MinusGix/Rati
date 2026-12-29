/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FactRecord
import Rati.Learning.ValueStorage

/-!
# Three exact alphabet sizes for the same accumulating experiment

Preserve the facts that can be learned, every choice that can be made
reliably, or all decision values under all priors. These are nested
requirements with different minimal records.
-/

noncomputable section
namespace Rati.Condensation.Record
open Set Filter Rati.Learning
open Rati.Learning.Channel JointOverlap CommonRecovery
open scoped Topology

open DecisionTest
variable {Θ Y M : Type} [Fintype Θ] [Nonempty Θ] [Fintype Y] [Nonempty Y]
  [Fintype M] [Nonempty M] {Z : ℕ → Type} [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
  {F : ∀ n, Channel Θ (Z n) ℝ} {B : Channel Θ Y ℝ}
  {π : ProbDist Θ ℝ} {G : ∀ n, Channel (Z n) M ℝ}

theorem retains_of_limit (l : LimitExperiment F B)
    (h : LimitExperiment (fun n => (G n).comp (F n)) B) : Retains F G := by
  intro A ok a
  apply criterion.mpr
  exact fun S k => a.allows S ((at_limit l).mpr ((at_limit h).mp k))

/-- The sizes respectively count components, maximal groups, and
posterior distributions. -/
theorem ordered (a : Refining F) (l : LimitExperiment F B) (p : ∀ i, 0 < π i) :
    Nat.card (Fact F) ≤ Nat.card (JointOverlap.Group F) ∧
      Nat.card (JointOverlap.Group F) ≤ Fintype.card (Answers B π) := by
  classical
  constructor
  · let _ := Fintype.ofFinite (JointOverlap.Group F)
    obtain ⟨d, h⟩ := JointOverlap.deterministic (Function.Embedding.refl (JointOverlap.Group F))
    rw [Nat.card_eq_fintype_card (α := JointOverlap.Group F)]
    exact Record.card_lower (keeps_of_retains h)
  obtain ⟨d, h⟩ := DecisionTest.deterministic l p
    (le_refl (Fintype.card (Answers B π)))
  exact JointOverlap.card_lower a (retains_of_limit l h)

/-- The three equivalences hold simultaneously for a common
candidate output alphabet. Each upper bound can be achieved by
a deterministic function of the observation at that horizon. -/
theorem sizes (a : Refining F) (l : LimitExperiment F B) (p : ∀ i, 0 < π i) :
    ((∃ G : ∀ n, Channel (Z n) M ℝ, Keeps F G) ↔ Nat.card (Fact F) ≤ Fintype.card M) ∧
    ((∃ G : ∀ n, Channel (Z n) M ℝ, Retains F G) ↔
      Nat.card (JointOverlap.Group F) ≤ Fintype.card M) ∧
    ((∃ G : ∀ n, Channel (Z n) M ℝ, LimitExperiment (fun n => (G n).comp (F n)) B) ↔
      Fintype.card (Answers B π) ≤ Fintype.card M) :=
  ⟨Record.storage_iff, JointOverlap.storage_iff a, DecisionTest.storage_iff l p⟩

end Rati.Condensation.Record
