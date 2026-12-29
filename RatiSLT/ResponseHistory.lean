/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SeparatingHistory
import RatiSLT.LogitEstimator
import RatiSLT.ResponseOrder

/-! # Bayesian response families and visible Taylor data

At each order, the stream tells us whether the accumulated squared
probe strength diverged. Record that fact separately from the estimated
derivative, since a visible zero is different from a missing value.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

open BinaryEvidence.HistoryModel

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} {H : ProbePlan}
    {r : W → ℝ → ℝ} {f g : ℝ → ℝ} {n k : ℕ} {s : Stream}

theorem continuous_choice (b : Bool) : Continuous fun z => choice z b := by
  simp only [choice, Rati.Irrationality.boltzPolicy_apply, Fintype.sum_bool]
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  intro z
  positivity

theorem measurable_choice (b : Bool) : Measurable fun z => choice z b :=
  (continuous_choice b).measurable

theorem measurable_plan_law {F : W → ProbePlan} {x : W → ℝ}
    (hF : ∀ n a, Measurable fun w => (F w).pick n a) (hx : Measurable x) (a : Row n) :
    Measurable fun w => (F w).law (x w) n a := by
  simp only [law_apply, likelihood, probes]
  exact Finset.measurable_fun_prod _ fun i _ => (measurable_choice _).comp ((hF _ _).mul hx)

/-- The parameter can affect the whole feedback rule as well as its scale. -/
def historyModel (F : W → ProbePlan) (x : W → ℝ)
    (hF : ∀ n a, Measurable fun w => (F w).pick n a) (hx : Measurable x) : HistoryModel W where
  rows n := ⟨fun w => (F w).law (x w) n, measurable_plan_law hF hx⟩
  stream w := (F w).actionLaw (x w)
  prob _ := inferInstance
  hasRows w := (F w).follows_actionLaw (x w)

/-- A common probing strategy with an uncertain response function. -/
def responseModel (H : ProbePlan) (r : W → ℝ → ℝ)
    (hr : ∀ d, Measurable fun w => r w d) : HistoryModel W :=
  historyModel (fun w => H.readout (r w)) (fun _ => 1) (fun n a => hr (H.pick n a))
    measurable_const

theorem response_stream (H : ProbePlan) (hr : ∀ d, Measurable fun w => r w d) (w : W) :
    (H.responseModel r hr).stream w = (H.readout (r w)).actionLaw 1 := rfl

theorem measurable_inputs (H : ProbePlan) (n : ℕ) :
    Measurable fun s => H.inputs coord s n :=
  (measurable_of_finite (H.pick n)).comp (continuous_history n).measurable

theorem measurable_visible (H : ProbePlan) (k : ℕ) :
    MeasurableSet {s | visible (H.inputs coord s) k} := by
  simp_rw [visible, not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => sq_nonneg _)]
  exact measurableSet_tendsto _ fun n => Finset.measurable_fun_sum _ fun i _ =>
    ((H.measurable_inputs i).pow_const k).pow_const 2

abbrev VisibleData := ℕ → Bool × ℝ

open Classical in
def observedData (H : ProbePlan) (s : Stream) : VisibleData := fun k =>
  if visible (H.inputs coord s) k then
    (true, limsup (fun n => H.logitEstimate k n (history coord n s)) atTop)
  else (false, 0)

open Classical in
def derivativeData (V : ℕ → Prop) (f : ℝ → ℝ) : VisibleData := fun k =>
  if V k then (true, iteratedDeriv k f 0) else (false, 0)

theorem measurable_observedData (H : ProbePlan) : Measurable H.observedData := by
  refine Measurable.of_eval fun k => Measurable.ite (H.measurable_visible k)
    (measurable_const.prodMk ?_) measurable_const
  exact Measurable.limsup fun n => (measurable_of_finite (H.logitEstimate k n)).comp
    (continuous_history n).measurable

theorem observedData_eq (H : ProbePlan) (hf : AnalyticAt ℝ f 0) :
    ∀ᵐ s ∂(H.readout f).actionLaw 1, Tendsto (H.inputs coord s) atTop (𝓝 0) →
      H.observedData s = derivativeData (visible (H.inputs coord s)) f := by
  filter_upwards [((H.readout f).follows_actionLaw 1).logit_limit hf] with s hs hd
  funext k
  by_cases hk : visible (H.inputs coord s) k
  · simp only [observedData, derivativeData, ite_eq_left hk, (hs hd k hk).limsup_eq]
  · simp only [observedData, derivativeData, ite_eq_right hk]

theorem derivativeData_eq_iff {V : ℕ → Prop} :
    derivativeData V f = derivativeData V g ↔
      ∀ k, V k → iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
  constructor
  · intro h k hk
    simpa only [derivativeData, ite_eq_left hk] using congrArg Prod.snd (congrFun h k)
  · intro h
    funext k
    by_cases hk : V k
    · simp [derivativeData, hk, h k hk]
    · simp [derivativeData, hk]

end Rati.SLT.DiscountProbe.ProbePlan
