/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ActionStability

/-! # Paying for threshold mistakes with a second moment

When a wrong choice costs g, it suffices for the score on
every such mistake to deviate from its mean by a margin that
balances g with the variance bound. No tail assumption is needed.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Rati.Math

variable {A W : Type*} [Fintype A] {g t v c : ℝ} {L z : A → ℝ}
    {u : W → Bool → ℝ} {x : W}

theorem margin_loss (p : ProbDist A ℝ) (hg : 0 < g) (ht : 0 ≤ t) (hl : ∀ i, L i ≤ g)
    (hv : p.expect (fun i => (z i - p.expect z) ^ 2) ≤ v)
    (h : ∀ i, 0 < L i → g + t * v ≤ |2 * t * (z i - p.expect z)|) : p.expect L ≤ t := by
  have hn : 0 ≤ v := le_trans (by
    simpa only [ProbDist.expect_const] using
      p.expect_mono (f := fun _ => 0) (fun i => sq_nonneg (z i - p.expect z))) hv
  have hm : 0 < g + t * v := by positivity
  have hb (i) : (g + t * v) ^ 2 * L i ≤ g * ((2 * t) ^ 2 * (z i - p.expect z) ^ 2) := by
    rw [← mul_pow, ← sq_abs (2 * t * (z i - p.expect z))]
    rcases le_or_gt (L i) 0 with hi | hi
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hi).trans (by positivity)
    rw [mul_comm _ (L i)]
    exact mul_le_mul (hl i) (pow_le_pow_left₀ hm.le (h i hi) 2) (sq_nonneg _) hg.le
  have hh := p.expect_mono hb
  rw [ProbDist.expect_const_mul, ProbDist.expect_const_mul, ProbDist.expect_const_mul] at hh
  refine le_of_mul_le_mul_left (hh.trans ?_) (pow_pos hm 2)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) hg.le) ?_
  linarith only [mul_nonneg ht (sq_nonneg (g - t * v))]

omit [Fintype A] in
theorem regret_abs_gap (u : W → Bool → ℝ) (x : W) (a : Bool) :
    actionRegret u x a ≤ |payoffGap u true false x| := by
  rw [actionRegret, finMax_bool, sub_le_iff_le_add, max_le_iff, payoffGap]
  cases a <;> constructor <;> linarith only [abs_nonneg (u x true - u x false),
    le_abs_self (u x true - u x false), neg_le_abs (u x true - u x false)]

def thresholdAction (s : ℝ) := decide (0 ≤ s)

omit [Fintype A] in
theorem threshold_mistake {s : ℝ} (h : 0 < actionRegret u x (thresholdAction s)) :
    (0 < payoffGap u true false x ∧ s < 0) ∨ (payoffGap u true false x < 0 ∧ 0 ≤ s) := by
  by_cases hs : 0 ≤ s
  · refine Or.inr ⟨sub_neg.mpr (lt_of_not_ge fun hu => ?_), hs⟩
    simp [actionRegret, thresholdAction, hs, finMax_bool, max_eq_left hu] at h
  refine Or.inl ⟨sub_pos.mpr (lt_of_not_ge fun hu => ?_), not_le.mp hs⟩
  simp [actionRegret, thresholdAction, hs, finMax_bool, max_eq_right hu] at h

theorem threshold_loss (p : ProbDist A ℝ) (ht : 0 < t)
    (hv : p.expect (fun i => (z i - p.expect z) ^ 2) ≤ v)
    (h₁ : t ≤ payoffGap u true false x →
      payoffGap u true false x + t * v ≤ c + 2 * t * p.expect z)
    (h₂ : payoffGap u true false x ≤ -t →
      c + 2 * t * p.expect z ≤ payoffGap u true false x - t * v) :
    p.expect (fun i => actionRegret u x (thresholdAction (c + 2 * t * z i))) ≤ t := by
  rcases le_or_gt |payoffGap u true false x| t with hs | hs
  · exact (p.expect_mono (g := fun _ => t) (fun _ =>
      (regret_abs_gap _ _ _).trans hs)).trans_eq (p.expect_const _)
  refine margin_loss p (ht.trans hs) ht.le (fun _ => regret_abs_gap _ _ _) hv fun i hi => ?_
  rcases threshold_mistake hi with ⟨hg, hz⟩ | ⟨hg, hz⟩
  · rw [abs_of_pos hg] at hs
    rw [abs_of_pos hg]
    exact le_trans (by linarith only [h₁ hs.le, hz]) (neg_le_abs _)
  rw [abs_of_neg hg] at hs
  rw [abs_of_neg hg]
  exact le_trans (by linarith only [h₂ (by linarith only [hs]), hz]) (le_abs_self _)

omit [Fintype A] in
theorem binary_regret_eq (u : W → Bool → ℝ) (x : W) (b : Bool) :
    actionRegret u x b = if b then max 0 (-payoffGap u true false x)
      else max (payoffGap u true false x) 0 := by
  cases b <;> simp [actionRegret, finMax_bool, ← max_sub_sub_right, payoffGap, neg_sub]

omit [Fintype A] in
theorem binary_regret_continuous [TopologicalSpace W]
    (h : Continuous (payoffGap u true false)) (b : Bool) :
    Continuous (fun x => actionRegret u x b) := by
  simp only [binary_regret_eq]
  cases b
  · exact h.max continuous_const
  exact continuous_const.max h.neg

end Rati.Learning.Experiments
