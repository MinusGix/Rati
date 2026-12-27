/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateSymmetric

/-!
# Three actions are sometimes necessary

At the fair prior a binary symmetric error and an erasure can
give the same guessing accuracy. A third option valued between
a mistake and a correct guess exposes a strictly larger difference
than any binary decision at that prior.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

def fairWeights (_ : Bool) : ℝ := 1 / 2

def binaryLoss (c u : ℝ) := loss c u / (2 * (1 - crossover c u))

variable {c u ε : ℝ} (hc : c ∈ Icc 0 (1 / 2 : ℝ)) (hu : u ∈ Icc 0 (1 / 2 : ℝ))

/-- All binary decisions at the fair prior, including asymmetric
payoffs with values anywhere in the allowed interval. -/
theorem binary_limit :
    Binary (flipped hc hu) (erased hc hu) fairWeights ε ↔ binaryLoss c u ≤ ε := by
  have p : ∀ i, 0 < fairWeights i := by intro; norm_num [fairWeights]
  have a := (crossover_le hc hu).2
  let r := crossover c u
  have d : 0 < 2 * (1 - r) := by unfold r; linarith only [a]
  have k₀ : cut (flipped hc hu) false = r := by rw [flipped,cascade,cut_false]
  have k₁ : cut (flipped hc hu) true = 1 - r := by rw [flipped,cascade,cut_true]
  have s : factor fairWeights r = 2 * (1 - r) := by
    rw [factor_left p (s := 1 / 2) (by norm_num [fairWeights]) a]
    simp [fairWeights,r]
    ring
  have t : factor fairWeights (1 - r) = 2 * (1 - r) := by
    have l : 1 / 2 ≤ 1 - r := by unfold r; linarith only [a]
    rw [factor_right p (s := 1 / 2) (by norm_num [fairWeights]) l]
    unfold fairWeights
    ring
  rw [binary_iff_tests _ _ p (s := 1 / 2) (by norm_num) (by norm_num [fairWeights]),
    fair_tie,Bool.forall_bool,k₀,k₁,s,t,left_gap,right_gap,binaryLoss,div_le_iff₀ d,mul_comm ε]
  refine ⟨fun h => h.2.2.1,fun z => ?_⟩
  have q := nonneg_of_mul_nonneg_right ((loss_nonneg hc hu).trans z) d
  exact ⟨q,mul_nonneg (factor_pos p (by norm_num)).le q,z,z⟩

/-- Either guess receives unit payoff when correct and zero
otherwise. Declining to guess pays 1 minus the crossover. -/
def decline (s : ℝ) := three (1 / 2) (1 / 2) s (1 - s)

theorem decline_bound {s : ℝ} (hs : s ∈ Icc 0 (1 / 2 : ℝ)) (x : Bool) (i : Option Bool) :
    decline s x i ∈ Icc 0 (fairWeights x) := by
  refine three_bounds (by norm_num) (by norm_num) ⟨hs.1,hs.2.trans (by norm_num)⟩
    ⟨by linarith only [hs.2],by linarith only [hs.1]⟩ ?_ ?_ x i <;> unfold fairWeights <;> ring

theorem decline_peak {v : ℝ} (hv : v ∈ Icc 0 (1 / 2 : ℝ)) :
    (erased hc hv).optimum (decline (crossover c u)) -
    (flipped hc hu).optimum (decline (crossover c u)) = peak c u v := by
  have t := (crossover_le hc hu).2
  rw [decline,three_gap _ _ (by norm_num) (by norm_num) (by linarith only [t]),
    left_peak,right_peak]
  ring

theorem decline_gap :
    (erased hc hu).optimum (decline (crossover c u)) -
    (flipped hc hu).optimum (decline (crossover c u)) = loss c u :=
  decline_peak hc hu hu

/-- The fair prior alone witnesses the full uniform deficiency.
The three-action game attains it. -/
theorem fair_loss :
    IsGreatest ((flipped hc hu).gains (erased hc hu) fairWeights) (loss c u) := by
  refine ⟨(decline_gap hc hu) ▸ mem_gains _ _ (decline_bound (crossover_mem hc hu)),?_⟩
  obtain ⟨G,h⟩ := (best_simulation (flipped hc hu) (erased hc hu)).1
  apply (fixed_iff fairWeights (fun _ => by norm_num [fairWeights])).mp
  refine ⟨G,?_⟩
  rw [meanError,Fintype.sum_bool,fairWeights,fairWeights]
  simp_rw [uniform_loss] at h
  linarith only [h false,h true]

theorem strict (a : c < 1 / 2) (b : 0 < u) (g : u < 1 / 2) :
    0 < binaryLoss c u ∧ binaryLoss c u < loss c u := by
  have p : 0 < 1 - 2 * c := by linarith only [a]
  have q : 0 < 1 - 2 * u := by linarith only [g]
  have v : 0 < loss c u := by
    rw [loss,peak,crossover,add_sub_cancel_left]
    exact mul_pos q (mul_pos p b)
  have d : 1 < 2 * (1 - crossover c u) := by
    unfold crossover
    linarith only [mul_pos p q]
  exact ⟨div_pos v (one_pos.trans d),div_lt_self v d⟩

end Rati.Learning.Channel.TwoState
