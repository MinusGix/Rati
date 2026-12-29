/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ObservedScore
import RatiSLT.MixtureExpansion
import RatiSLT.PanelEntropy

/-! # Observed score moments of an independent panel

The null mean of observed information is the Fisher information.
Its variance and the expected sum of fourth powers are bounded
by the same sum of individual fourth moments.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y : W} {N : I → ℕ}

def panelScores (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W)
    (v : Data N Y) (j : Σ i, Fin (N i)) :=
  mixtureScore (p j.1 x) (p j.1 y) (v j.1 j.2)

def panelFourth (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :=
  ∑ i, (N i : ℝ) * (p i x).expect (fun a => mixtureScore (p i x) (p i y) a ^ 4)

theorem panelFourth_budget (N : I → ℕ) (hx : ∀ i a, 0 < p i x a) (y : W) :
    panelFourth N p x y ≤ panelScoreBudget N p x y := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have he := mixture_fourth (hx i) (p i y) 0
  rw [mixtureLaw_zero] at he
  exact he.trans (le_mul_of_one_le_left (scoreBudget_nonneg (hx i) _) (by norm_num))

variable [DecidableEq I]

theorem panelScores_mean (N : I → ℕ) (hx : ∀ i a, 0 < p i x a) (y : W) :
    (joint N p x).expect (fun v => observedInfo (panelScores N p x y v)) =
      panelInfo N p x y := by
  unfold observedInfo panelScores
  simp only [Fintype.sum_sigma]
  refine (total_mean N p x (fun j => mixtureScore (p j.1 x) (p j.1 y) j.2 ^ 2)).trans ?_
  rw [linear, Fintype.sum_sigma, panelInfo]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mixtureScore_second (hx i)]
  simp only [counts, ProbDist.expect, Finset.mul_sum, mul_assoc]

theorem panelScores_fourth (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :
    (joint N p x).expect (fun v => sampleFourth (panelScores N p x y v)) =
      panelFourth N p x y := by
  unfold sampleFourth panelScores
  simp only [Fintype.sum_sigma]
  refine (total_mean N p x (fun j => mixtureScore (p j.1 x) (p j.1 y) j.2 ^ 4)).trans ?_
  rw [linear, Fintype.sum_sigma, panelFourth]
  simp only [counts, ProbDist.expect, Finset.mul_sum, mul_assoc]

theorem panelScores_variance (N : I → ℕ) (hx : ∀ i a, 0 < p i x a) (y : W) :
    (joint N p x).expect (fun v => (observedInfo (panelScores N p x y v) -
      panelInfo N p x y) ^ 2) ≤ panelFourth N p x y := by
  rw [← panelScores_mean N hx y]
  unfold observedInfo panelScores
  simp only [Fintype.sum_sigma]
  refine (total_variance N p x
    (fun j => mixtureScore (p j.1 x) (p j.1 y) j.2 ^ 2)).trans_eq ?_
  rw [quadratic, Fintype.sum_sigma, panelFourth]
  simp only [counts, ProbDist.expect, Finset.mul_sum, mul_assoc, ← pow_mul]

end Rati.SLT.Switch
