/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RuleExpense

/-! # One rule for every fixed prior

This order of quantifiers imposes a uniform bound on
statewise expense in addition to the pointwise limits.
The resulting regret need only converge prior by prior.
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
    {d : ∀ n, Y n → ProbDist Bool ℝ} {s : ℝ}

def UniversalRule (P : ∀ n, LawFamily W (Y n)) (d : ∀ n, Y n → ProbDist Bool ℝ)
    (C : ℕ → ℝ) : Prop :=
  ∀ ρ : ProbabilityMeasure W, Tendsto (fun n =>
    D.ruleRisk (P n) (ρ : Measure W) (d n) (C n)) atTop (𝓝 0)

def CommonRule (P : ∀ n, LawFamily W (Y n)) (C : ℕ → ℝ) : Prop :=
  ∃ d, D.UniversalRule P d C

theorem learning_of_use (π : Measure W) [IsProbabilityMeasure π] (hc : Tendsto C atTop atTop)
    (hu : Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 1))
    (hv : Tendsto (fun n => C n * D.weightedUse (P n) π (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n)) atTop (𝓝 0) := by
  have ht := (D.risk_overhead π hc hu).add hv
  rw [add_zero] at ht
  refine squeeze_zero (fun n => D.ruleRisk_nonneg _ _ _ _) ?_ ht
  intro n
  rw [add_right_comm]
  exact D.rule_upper _ _ _ _

theorem universal_of_expense (hc : Tendsto C atTop atTop)
    (hu : Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 1))
    (hv : ∀ w, Tendsto (fun n => D.expense (P n) (d n) (C n) w) atTop (𝓝 0))
    (hb : D.BoundedExpense P d C) : D.UniversalRule P d C := by
  intro ρ
  obtain ⟨M, hM, hm⟩ := hb
  apply D.learning_of_use _ hc hu
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := (ρ : Measure W))
    (F := fun n => D.expense (P n) (d n) (C n)) (f := fun _ => 0) (fun _ => M)
    (.of_forall fun n => (D.expense_integrable _ _ _ _).aestronglyMeasurable)
    ((hm.and (hc.eventually (eventually_ge_atTop 0))).mono fun n h =>
      .of_forall fun w => by
        rw [Real.norm_of_nonneg (D.expense_nonneg _ _ h.2 w)]
        exact h.1 w)
    (integrable_const _) (.of_forall hv)
  simpa only [integral_zero, D.expense_integral] using ht

theorem universal_iff (hc : Tendsto C atTop atTop) :
    D.UniversalRule P d C ↔
      Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 1) ∧
      (∀ w, Tendsto (fun n => D.expense (P n) (d n) (C n) w) atTop (𝓝 0)) ∧
      D.BoundedExpense P d C := by
  refine ⟨fun h => ?_, fun h => D.universal_of_expense hc h.1 h.2.1 h.2.2⟩
  have hh (w : W) : Tendsto (fun n => D.ruleRisk (P n) (Measure.dirac w) (d n) (C n))
      atTop (𝓝 0) := h ⟨Measure.dirac w, inferInstance⟩
  refine ⟨D.uptake_of_learning P _ d (by simp) (hh D.endpoint), fun w => ?_, ?_⟩
  · have ht := D.weightedUse_of_learning P _ d hc (hh w)
    exact ht.congr fun n => by rw [← D.expense_integral, integral_dirac]
  by_contra he
  obtain ⟨ρ, _, u, hu, ht⟩ := D.expense_obstruction hc he
    (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop ht _ ((h ρ).comp hu)

end PricedChoice

end Rati.SLT.LawFamily
