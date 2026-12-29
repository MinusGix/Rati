/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PricePenalty
import RatiSLT.ScreenedLearning

/-! # The exact cost of learning across two priors

For budgets bounded below by a positive constant, learning
under the target prior is compatible with the other prior's
budget exactly when the target is learnable and the budget
dominates the other prior's priced volume by a diverging
factor. The rule in the proof is deterministic.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] [MeasurableSingletonClass W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π : Measure W} [IsProbabilityMeasure π] {C : ℕ → ℝ}
open SingularLearningTheory

variable {T B : ℕ → ℝ} {K : W → ℝ} {l m b : ℝ} {d : ∀ n, Y n → ProbDist Bool ℝ}
    {ν : Measure W} [IsProbabilityMeasure ν]

omit [MeasurableSingletonClass W] in
theorem optimal_of_rule (h : Tendsto (fun n => D.ruleRisk (P n) ν (d n) (C n))
    atTop (𝓝 0)) :
    Tendsto (fun n => (P n).optimalRisk ν (D.regret (C n))) atTop (𝓝 0) :=
  squeeze_zero (fun n => (P n).optimalRisk_nonneg (D.bounded _) ν)
    (fun n => (P n).optimalRisk_le_mixed (D.bounded _) (d n)) h

theorem risk_budget_iff (he : EndpointScale P D.endpoint K T)
    (hj : LocallyContiguous P D.endpoint K T)
    (hp : 0 < π.real {D.endpoint}) (hq : 0 < ν.real {D.endpoint})
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (hl : 0 < l) (hc : Tendsto C atTop atTop) (hb : 0 < b)
    (hB : ∀ᶠ n in atTop, b ≤ B n) :
    (∃ d : ∀ n, Y n → ProbDist Bool ℝ,
      Tendsto (fun n => D.ruleRisk (P n) ν (d n) (C n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, D.ruleRisk (P n) π (d n) (C n) ≤ B n) ↔
    Tendsto (fun n => (P n).optimalRisk ν (D.regret (C n))) atTop (𝓝 0) ∧
    Tendsto (fun n => C n * laplaceScale l m (T n) / B n) atTop (𝓝 0) := by
  constructor
  · rintro ⟨q, hq', hr⟩
    exact ⟨D.optimal_of_rule hq', D.risk_budget_necessary he.grows he.measurable hj hv hl hc
      (D.uptake_of_learning P ν q hq hq') hb hB hr⟩
  rintro ⟨ho, hs⟩
  let q : ∀ n, Y n → ProbDist Bool ℝ :=
    fun n y => ProbDist.dirac ((P n).posteriorAction ν (D.regret (C n)) y)
  have hq' : Tendsto (fun n => D.ruleRisk (P n) ν (q n) (C n)) atTop (𝓝 0) := by
    simpa only [q, D.mixed_optimum] using ho
  have ht : ∀ᶠ n in atTop, 0 < B n / 2 :=
    hB.mono fun _ hn => half_pos (hb.trans_le hn)
  have hr : Tendsto (fun n => C n * laplaceScale l m (T n) / (B n / 2)) atTop (𝓝 0) := by
    have hu := hs.mul_const 2
    rw [zero_mul] at hu
    exact hu.congr fun n => by rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  let q' := fun n => D.screened (P n) π (q n) (C n) (B n / 2)
  have hd : Tendsto (fun n => D.ruleRisk (P n) ν (q' n) (C n)) atTop (𝓝 0) :=
    D.screened_learns hc hq hq' (D.screened_rare he hp hv hl hc ht hr)
  refine ⟨q', hd, ?_⟩
  have ha := D.risk_overhead π hc (D.uptake_of_learning P ν q' hq hd)
  filter_upwards [ha.eventually (gt_mem_nhds (half_pos hb)), hB, ht] with n hn hn' ht'
  have hh : C n * D.weightedUse (P n) π (q' n) ≤ B n / 2 :=
    D.screened_cap (P n) π (q n) (C n) _ ht'.le
  linarith only [D.rule_upper (P n) π (q' n) (C n), hn, hn', hh]

end PricedChoice

end Rati.SLT.LawFamily
