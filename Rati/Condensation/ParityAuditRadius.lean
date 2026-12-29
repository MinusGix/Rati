/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAuditTable

/-!
# Reading the constraints of the five-action table one output at a time

The excess over passing gives a common allowance for two agreement
lower bounds and two disagreement upper bounds. The allowances add
up to exactly the scaled excess in optimal value.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public.Audit
open Set TwoReader Masks Rati.Learning
open Channel Rati.Math

variable (n : Noise)

/-- The observed column respects all four inequalities up to t. -/
structure Fits (f : State → ℝ) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  low (b : Bool) : ratio n * (center f - t) ≤ f (b, b)
  high (b : Bool) : f (b, !b) ≤ center f + t

def radius (f : State → ℝ) :=
  (finMax (fun a => ∑ x, f x * weighted (prior n) (test n) x a) -
    ∑ x, f x * weighted (prior n) (test n) x none) / (n.p / 2)

theorem radius_le (f : State → ℝ) (t : ℝ) : radius n f ≤ t ↔ Fits n f t := by
  rw [radius, div_le_iff₀ (half_pos n.pos), ← finMax_sub_const, finMax_le_iff]
  have e (a : State) :
      (∑ x, f x * weighted (prior n) (test n) x (some a)) -
        ∑ x, f x * weighted (prior n) (test n) x none = gain n f a := by
    simp only [gain, mul_sub, Finset.sum_sub_distrib]
  have l (b : Bool) : gain n f (b,b) ≤ t * (n.p / 2) ↔
      ratio n * (center f - t) ≤ f (b,b) := by
    rw [gain_agreement]
    conv_rhs => rw [← mul_le_mul_iff_right₀ (mass_pos n)]
    have d := congrArg (fun r => r * t) (odds n)
    constructor <;> intro h <;> linarith only [h, d]
  have u (b : Bool) : gain n f (b,!b) ≤ t * (n.p / 2) ↔
      f (b,!b) ≤ center f + t := by
    rw [gain_disagreement, mul_comm t, mul_le_mul_iff_right₀ (half_pos n.pos)]
    exact sub_le_iff_le_add'
  constructor
  · intro h
    refine ⟨?_, fun b => (l b).mp ?_, fun b => (u b).mp ?_⟩
    · have a := h none
      rw [sub_self] at a
      exact nonneg_of_mul_nonneg_left a (half_pos n.pos)
    · rw [← e]
      exact h _
    · rw [← e]
      exact h _
  rintro h (_ | ⟨i, j⟩)
  · rw [sub_self]
    exact mul_nonneg h.nonneg (half_pos n.pos).le
  rw [e]
  by_cases b : i = j
  · subst j
    exact (l i).mpr (h.low i)
  obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
  exact (u i).mpr (h.high i)

theorem fits (f : State → ℝ) : Fits n f (radius n f) :=
  (radius_le n f _).mp le_rfl

variable {Y : Type} [Fintype Y] (K : Channel State Y ℝ)

abbrev column (y : Y) (x : State) := K x y

theorem passing :
    K.payoff (weighted (prior n) (test n)) (fun _ => none) = base n := by
  simp only [payoff, score, ProbDist.expect_const, baseline]

theorem base_le : base n ≤ K.bayesValue (prior n) (test n) :=
  (passing n K).symm.trans_le (payoff_le_optimum K _ _)

theorem total :
    ∑ y, radius n (column K y) =
      (K.bayesValue (prior n) (test n) - base n) / (n.p / 2) := by
  simp only [radius, column, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [bayesValue, optimum_sum, Finset.sum_comm (f := fun y x =>
    K x y * weighted (prior n) (test n) x none)]
  exact congrArg (fun v => (_ - v) / (n.p / 2)) (passing n K)

theorem bit_value : (bitChannel n).bayesValue (prior n) (test n) = base n := by
  apply le_antisymm _ (base_le n _)
  apply sub_nonpos.mp
  suffices h : (bitChannel n).bayesValue (prior n) (test n) - base n ≤
      0 * (n.p / 2) by simpa using h
  rw [← div_le_iff₀ (half_pos n.pos), ← total]
  apply Finset.sum_nonpos
  intro y _
  apply (radius_le _ _ _).mpr
  have h := (flip_mem ⟨n.pos, n.small⟩).2
  refine ⟨le_rfl, fun b => ?_, fun b => ?_⟩ <;>
    cases y <;> cases b <;>
    simp [column, center, ratio, bit_true, bit_false, announce] <;> linarith

end Rati.Condensation.NoisyParity.Words.Public.Audit
