/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SimulationHull
import Rati.Learning.Decisions

/-!
# The finite randomization criterion and the Blackwell comparison theorem
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {ε : ℝ}

/-- For each payoff table, allow a different deterministic rule.
It suffices to match the identity rule after L to obtain a single
randomized simulator with a uniform total variation guarantee. -/
theorem simulates_iff [Nonempty Z] (p : 0 ≤ ε) :
    K.Simulates L ε ↔
      ∀ u : Θ → Z → ℝ, ∃ d, L.score u ≤ K.payoff u d + ε * spread u :=
  ⟨fun h u => h.transfer u _root_.id,Simulation.of_scores K ε L p⟩

/-- A version with all deterministic rules after L and the same
finite action space as its observation alphabet. -/
theorem transfer_iff [Nonempty Z] (p : 0 ≤ ε) :
    K.Simulates L ε ↔ ∀ (u : Θ → Z → ℝ) (d : Z → Z),
      ∃ a, L.payoff u d ≤ K.payoff u a + ε * spread u :=
  ⟨fun h => h.transfer,fun h => (simulates_iff p).mpr fun u => h u _root_.id⟩

/-- Blackwell's theorem. At zero tolerance even deterministic rules
test for the existence of a common stochastic postprocessing. -/
theorem blackwell_iff [Nonempty Z] :
    K.BlackwellDominates L ↔ ∀ u : Θ → Z → ℝ, ∃ d, L.score u ≤ K.payoff u d := by
  rw [← simulates_zero,simulates_iff le_rfl]
  simp only [zero_mul,add_zero]

/-- A scalar objective witness for every failed simulation. -/
theorem exists_gap [Nonempty Z] (p : 0 ≤ ε) (h : ¬K.Simulates L ε) :
    ∃ u : Θ → Z → ℝ, ∀ d, K.payoff u d + ε * spread u < L.score u := by
  rw [simulates_iff p] at h
  push Not at h
  exact h

open Classical in
/-- Optimal deterministic payoff, with any prior already absorbed
into the rows. -/
def optimum [Nonempty A] (K : Channel Θ Y ℝ) (u : Θ → A → ℝ) :=
  finMax (K.payoff u)

theorem Simulates.optimum_le [Nonempty A] (h : K.Simulates L ε) (u : Θ → A → ℝ) :
    L.optimum u ≤ K.optimum u + ε * spread u := by
  classical
  apply finMax_le_iff.mpr
  intro d
  obtain ⟨a,t⟩ := h.transfer u d
  exact t.trans (add_le_add_left (le_finMax _ a) _)

theorem optimum_iff [Nonempty Z] (p : 0 ≤ ε) :
    K.Simulates L ε ↔ ∀ u : Θ → Z → ℝ, L.optimum u ≤ K.optimum u + ε * spread u := by
  classical
  refine ⟨fun h => h.optimum_le,fun b => (simulates_iff p).mpr fun u => ?_⟩
  obtain ⟨d,e⟩ := finMax_exists (K.payoff u)
  exact ⟨d,(le_finMax (L.payoff u) _root_.id).trans
    ((b u).trans_eq (congrArg (· + ε * spread u) e))⟩

theorem blackwell_optimum_iff [Nonempty Z] :
    K.BlackwellDominates L ↔ ∀ u : Θ → Z → ℝ, L.optimum u ≤ K.optimum u := by
  rw [← simulates_zero,optimum_iff le_rfl]
  simp only [zero_mul,add_zero]

end Rati.Learning.Channel
