/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Reconstruction

/-!
# A fixed finite list of binary decisions for a complete experiment
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  {K : Channel X Y ℝ} {L : Channel X Z ℝ} {ε : ℝ}

open Classical in
/-- Accepting the bet pays the coefficient of the corresponding
state in a linear test. Declining always pays zero. -/
def bet (f : (X → ℝ) →ₗ[ℝ] ℝ) (x : X) (a : Bool) : ℝ :=
  if a then f (Pi.single x 1) else 0

theorem payoff_bet (K : Channel X Y ℝ) (f : (X → ℝ) →ₗ[ℝ] ℝ) (d : Y → Bool) :
    K.payoff (bet f) d = f (K.event (Finset.univ.filter fun y => d y)) := by
  classical
  let E := K.event (Finset.univ.filter fun y => d y)
  have e : E = ∑ x, E x • Pi.single x 1 := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  change _ = f E
  conv_rhs => rw [e,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul,smul_eq_mul]
  simp [ProbDist.expect,bet,E,event,Finset.sum_mul,Finset.sum_filter,mul_ite,ite_mul]

theorem bet_le_iff (K : Channel X Y ℝ) (f : (X → ℝ) →ₗ[ℝ] ℝ) :
    K.optimum (bet f) ≤ ε ↔ ∀ S, f (K.event S) ≤ ε := by
  classical
  rw [optimum,finMax_le_iff]
  refine ⟨fun h S => ?_,fun h d => (payoff_bet _ _ d).trans_le (h _)⟩
  have b := h (fun y => decide (y ∈ S))
  simpa [payoff_bet] using b

namespace Reconstruction

variable (r : K.Reconstruction)

/-- A fixed list of two-action tasks. The observation space of
the competitor does not enter this definition. -/
def bets (i : Y ⊕ X) := bet (r.test i)

theorem baseline (i : Y ⊕ X) : K.optimum (r.bets i) = 0 := by
  classical
  refine le_antisymm ((bet_le_iff K (r.test i)).mpr (r.test_event i)) ?_
  have h := le_finMax (K.payoff (bet (r.test i))) (fun _ => false)
  simpa [payoff,score,bet,ProbDist.expect,optimum,bets] using h

theorem simulates (h : ∀ i, L.optimum (r.bets i) ≤ ε) : K.Simulates L (2*ε) := by
  rw [two_mul]
  exact r.simulate (fun y => (bet_le_iff L (r.test (.inl y))).mp (h _))
    (fun x => (bet_le_iff L (r.test (.inr x))).mp (h _))

theorem dominates_iff :
    K.BlackwellDominates L ↔ ∀ i, L.optimum (r.bets i) ≤ 0 := by
  constructor
  · intro h i
    simpa [r.baseline] using (simulates_zero.mpr h).optimum_le (r.bets i)
  intro h
  have a := r.simulates h
  rw [mul_zero,simulates_zero] at a
  exact a

end Reconstruction

/-- Keep the same finite list while the competitor, including
the cardinality of its alphabet, varies arbitrarily. -/
theorem Complete.binary_tests (h : K.Complete) :
    ∃ u : Y ⊕ X → X → Bool → ℝ, (∀ i, K.optimum (u i) = 0) ∧
      ∀ {A : Type*} [Fintype A] (M : Channel X A ℝ) {δ : ℝ},
        (∀ i, M.optimum (u i) ≤ δ) → K.Simulates M (2*δ) := by
  obtain ⟨r⟩ := K.complete_iff_reconstruction.mp h
  exact ⟨r.bets,r.baseline,fun _ => r.simulates⟩

end Rati.Learning.Channel
