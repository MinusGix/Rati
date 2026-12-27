/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactCode
import Rati.Condensation.FiniteExperiment
import Rati.Learning.DecisionInvariance

/-!
# Exact implementation of all decision sets

The decision set formulation quantifies over randomized rules and
is independent of the reward, the prior and the number of actions.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X D : Type} [Fintype E] [Fintype D]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ} {n r : ℕ} {v ε : ℝ}

theorem ExactCode.published [NeZero n] (c : ExactCode μ x K n r v) (b : 1 ≤ r) :
    ∃ (S : Type) (_ : Fintype S) (M : Channel E (S × Fin n) ℝ),
      Published μ x n v M ∧ M.decisions = K.decisions := by
  obtain ⟨F,S,i,j,ν,z,s,y,h,u,a⟩ := c
  exact ⟨S,j,h.withIndex s,⟨F,i,ν,z,s,h,u,rfl⟩,Channel.decisions_eq.mpr (a.sampled b)⟩

open Filter in
theorem ExactAt.published (h : ExactAt μ x K v) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ (S : Type) (_ : Fintype S) (M : Channel E (S × Fin n) ℝ),
        Published μ x n (v+ε) M ∧ M.decisions = K.decisions := by
  filter_upwards [h.fixed e (le_refl 1)] with k c i
  exact c.published le_rfl

end Rati.Condensation.TwoReader.Experiment
