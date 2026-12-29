/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ForcedPrediction

/-! # A necessary tradeoff between average and worst regret

If a predictor exceeds the exponent compatible with a
given budget, one explicit sequence of populations
violates that budget by a fixed positive margin.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {p : unitInterval} {C : ℕ → ℝ} {f : Predictor S} {b w α : ℝ}

def budgetExponent (b w : ℝ) := ((1 + w / 4) / b) ^ 2 / 2

def frontier (b w : ℝ) := min (1 / 2) (budgetExponent b w)

theorem budgetExponent_pos (hb : 0 < b) (hw : 0 ≤ w) : 0 < budgetExponent b w := by
  unfold budgetExponent
  positivity

theorem budget_obstruction (hi : BoundedInfo S) (hs : Pooled S 1) (hp : 0 < p.val)
    (hb : 0 < b) (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b))
    (hw : 0 ≤ w) (ha : budgetExponent b w < α)
    (hr : PowerDecay S.exposure (predictionRisk S (equalMeanPrior p uniformWeight 0) C f) α) :
    ∃ u : ℝ, 1 + w / 4 < u ∧ Tendsto
      (fun n => pointRisk S C f n (probeFraction (C n) u)) atTop (𝓝 (4 * (u - 1))) := by
  have h : Continuous fun u : ℝ => (u / b) ^ 2 / 2 := by fun_prop
  have hu : ∀ᶠ u in 𝓝[>] (1 + w / 4), (u / b) ^ 2 / 2 < α :=
    (h.continuousAt.tendsto.eventually (gt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hu'⟩ := (hu.and self_mem_nhdsWithin).exists
  change 1 + w / 4 < u at hu'
  have ht := ((critical_window hi hs).of_ratio hs hb he).grows hs
  refine ⟨u, hu', ?_⟩
  simpa only [max_eq_left (show 0 ≤ u - 1 by linarith)] using
    forced_regret hi hs hp hb he (probe_location ht (show 0 ≤ u by linarith)) hu hr

theorem frontier_upper (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1)
    (hb : 0 < b) (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b))
    (hw : 0 ≤ w)
    (hr : PowerDecay S.exposure (predictionRisk S (equalMeanPrior p uniformWeight 0) C f) α)
    (hm : LossBudget (mixedMaximum S C f) w) : α ≤ frontier b w := by
  have hc := (critical_window hi hs).of_ratio hs hb he
  refine le_min (mixed_ceiling hi hs hc hp hp' hr) ?_
  by_contra! ha
  obtain ⟨u, hu, hv⟩ := budget_obstruction hi hs hp hb he hw ha hr
  have ht := hm.no_larger hv (.of_forall fun _ => pointRisk_le _ _ _ _)
  linarith

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
