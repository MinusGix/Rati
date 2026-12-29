/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.RegretFrontier

/-! # The power cost of requiring uniform prediction

Requiring worst conditional regret to go to zero gives the
same exponent as a zero asymptotic loss budget. Equivalently
the learner may keep the full average power precisely at
relative prices at most one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {p : unitInterval} {C : ℕ → ℝ} {b w α : ℝ}

def UniformExponent (S : Schedule) (p : unitInterval) (C : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ f : Predictor S, PowerDecay S.exposure
    (predictionRisk S (equalMeanPrior p uniformWeight 0) C f) α ∧
    Tendsto (mixedMaximum S C f) atTop (𝓝 0)

theorem uniform_exponent (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    UniformExponent S p C α ↔ α ≤ min (1 / 2) (1 / (2 * b ^ 2)) := by
  have h : frontier b 0 = min (1 / 2) (1 / (2 * b ^ 2)) := by
    unfold frontier budgetExponent
    congr 1
    field_simp
    ring
  rw [← h]
  constructor
  · rintro ⟨f, hr, ht⟩
    exact frontier_upper hi hs hp hp' hb he le_rfl hr (.of_limit ht)
  intro ha
  obtain ⟨ht, hr⟩ := frontier_attained hi hs hb he (w := 0) le_rfl
  exact ⟨_, (hr p).weaken ha, ht⟩

theorem half_exponent_iff (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) (hw : 0 ≤ w) :
    (∃ f : Predictor S, PowerDecay S.exposure
      (predictionRisk S (equalMeanPrior p uniformWeight 0) C f) (1 / 2) ∧
      LossBudget (mixedMaximum S C f) w) ↔ excessCost b ≤ w := by
  rw [regret_frontier hi hs hp hp' hb he hw, frontier, le_min_iff, and_iff_right le_rfl,
    budgetExponent, excessCost]
  have h : 0 < (1 + w / 4) / b := by positivity
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  nth_rw 1 [← one_pow 2 (M := ℝ)]
  rw [pow_le_pow_iff_left₀ zero_le_one h.le (by decide : (2 : ℕ) ≠ 0), le_div_iff₀ hb,
    ← le_div_iff₀' (by norm_num : (0 : ℝ) < 4), max_le_iff]
  constructor
  · intro h
    exact ⟨by linarith, by positivity⟩
  rintro ⟨hh, _⟩
  linarith

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
