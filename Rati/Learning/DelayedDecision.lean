/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SequentialBudget
import Rati.Learning.PredictionTail

/-!
# What a uniformly safe tail can still decide

Start displaying answers only after a prescribed sample size. Wherever
one answer cannot be isolated locally, a uniform error budget for that
tail bounds the chance of seeing any answer on it.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

open MeasureTheory ProbDist

variable {Θ E A : Type*}

/-- Suppress all answers strictly before time `N`. -/
def Decision.delay (D : Decision E A) (N : ℕ) : Decision E A :=
  fun n w => if N ≤ n then D n w else none

theorem Decision.delay_ever (D : Decision E A) (N : ℕ) :
    (D.delay N).answers.ever = (D.correct none).laterFailure N := by
  ext x
  simp only [answers, delay, PrefixEvent.ever, PrefixEvent.laterFailure, Reports.correct,
    mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_imp]

variable [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {K : Channel Θ E ℝ} {f : Θ → A} {D : Decision E A} {p : ProbDist E ℝ}

omit [MeasurableSingletonClass E] in
/-- Arbitrarily small bounds on some sufficiently late tails imply
stabilization. There is no requirement to sum over prefix lengths. -/
theorem PrefixEvent.eventually_of_tails {P : PrefixEvent E} {b : ℕ → ℝ}
    (ht : Tendsto b atTop (𝓝 0)) (h : ∀ i, ∃ N, p.stream.real (P.laterFailure N) ≤ b i) :
    ∀ᵐ x ∂p.stream, ∀ᶠ n in atTop, P n (samplePrefix n x) := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun i => ?_)) measureReal_nonneg
  obtain ⟨N,hi⟩ := h i
  refine le_trans (measureReal_mono ?_) hi
  intro x hx
  by_contra e
  apply hx
  filter_upwards [eventually_ge_atTop N] with n hn
  exact by_contra fun hn' => e ⟨n,hn,hn'⟩

theorem Safe.no_answer_tail {N : ℕ} {δ : ℝ} (h : Safe K f (D.delay N) δ)
    (hp : ¬ LocalMenu K f p 1) :
    p.stream.real ((D.correct none).laterFailure N) ≤ 2 * δ := by
  rw [← Decision.delay_ever]
  exact h.coverage_le hp

/-- On ambiguous laws, silence is the eventual output whenever the
remaining uniform risk tends to zero. -/
theorem Decision.eventually_none {b : ℕ → ℝ} (ht : Tendsto b atTop (𝓝 0))
    (h : ∀ i, ∃ N, Safe K f (D.delay N) (b i)) (hp : ¬ LocalMenu K f p 1) :
    ∀ᵐ x ∂p.stream, ∀ᶠ n in atTop, D n (samplePrefix n x) = none := by
  apply PrefixEvent.eventually_of_tails (P := D.correct none)
    (b := fun i => 2 * b i) (by simpa using ht.const_mul 2)
  intro i
  obtain ⟨N,hN⟩ := h i
  exact ⟨N,hN.no_answer_tail hp⟩

end Rati.Learning.Classification
