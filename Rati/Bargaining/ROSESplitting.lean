/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.WeightedROSE

/-!
# ROSE pays for splitting up, however its orders are weighted

A factory gains `1` by polluting and its two neighbours lose `2` each. As one party with a
neighbour, the factory gets `0` from the other neighbour. As two parties, for one of the two
neighbours, they get at least `1/2`. The weights on the orders may be chosen separately for each
game, so no scheme for setting them can avoid this.
-/

namespace Rati.Bargaining

open Rati.Math

/-- The factory (player `0`) and its two neighbours, whose own levers do nothing. -/
def factoryGame : NPlayerGame.{0} 3 ℚ where
  A _ := Bool
  U x := if x 0 = true then ![1, -2, -2] else 0

theorem factory_pays (y : Fin 3 → Bool) (h : y 0 = true) : factoryGame.U y 0 = 1 := by
  simp [factoryGame, h]

/-- The factory merged with one neighbour (player `0`), facing the other. The merged party's
idle lever is left out. -/
def factoryPairGame : NPlayerGame.{0} 2 ℚ where
  A _ := Bool
  U x := if x 0 = true then ![-1, -2] else 0

theorem factoryPair_value (w : Equiv.Perm (Fin 2) → ℚ) (h0 : ∀ σ, 0 ≤ w σ)
    (h1 : ∑ σ, w σ = 1) (i : Fin 2) : weightedRoseVal factoryPairGame w i = 0 := by
  have hmax : ∀ i, weightedRoseVal factoryPairGame w i ≤ 0 := fun i =>
    (weightedRoseVal_le_max _ w h0 h1 i).trans <| finMax_le_iff.mpr fun x => by
      simp only [factoryPairGame]
      split_ifs <;> fin_cases i <;> simp
  have hsum : 0 ≤ ∑ i, weightedRoseVal factoryPairGame w i := by
    rw [weightedRoseVal_pareto _ w h1 (by norm_num)]
    refine le_trans (le_of_eq ?_) (le_finMax _ fun _ => false)
    simp [factoryPairGame]
  rw [Fin.sum_univ_two] at hsum
  have a := hmax 0
  have b := hmax 1
  fin_cases i <;> simp <;> linarith

/-- **ROSE pays for splitting up**, for every weighting of the orders in both games. -/
theorem weightedRose_rewards_splitting (w₃ : Equiv.Perm (Fin 3) → ℚ) (w₂ : Equiv.Perm (Fin 2) → ℚ)
    (h₃ : ∀ σ, 0 ≤ w₃ σ) (s₃ : ∑ σ, w₃ σ = 1) (h₂ : ∀ σ, 0 ≤ w₂ σ) (s₂ : ∑ σ, w₂ σ = 1) :
    ∃ j : Fin 3, j ≠ 0 ∧ weightedRoseVal factoryPairGame w₂ 0 + 1 / 2 ≤
      weightedRoseVal factoryGame w₃ 0 + weightedRoseVal factoryGame w₃ j := by
  have hsec : 1 ≤ weightedRoseVal factoryGame w₃ 0 := by
    refine le_trans ?_ (weightedRoseVal_ge_maximin _ w₃ h₃ s₃ 0)
    refine le_trans ?_ (le_finMax (fun v : factoryGame.A 0 => finMin fun x : ∀ j, factoryGame.A j =>
      factoryGame.U (Function.update x 0 v) 0) (true : Bool))
    refine le_finMin_iff.mpr fun x => ?_
    exact (factory_pays _ (Function.update_self _ _ _)).ge
  have hsum : 0 ≤ ∑ i, weightedRoseVal factoryGame w₃ i := by
    rw [weightedRoseVal_pareto _ w₃ s₃ (by norm_num)]
    refine le_trans (le_of_eq ?_)
      (le_finMax _ fun _ => false)
    simp [factoryGame]
  rw [factoryPair_value w₂ h₂ s₂]
  rw [Fin.sum_univ_three] at hsum
  by_cases h : 1 / 2 ≤ weightedRoseVal factoryGame w₃ 0 + weightedRoseVal factoryGame w₃ 1
  · exact ⟨1, by decide, by linarith⟩
  · exact ⟨2, by decide, by linarith⟩

end Rati.Bargaining
