/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointAbstention

/-! # Opposing decisions at a common atom

When one prior admits learning and the other's priced volume
diverges, their optimal policies choose opposite actions on
the same histories with probability tending to one at the
endpoint. Any rules attaining the stated risks work.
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

omit [MeasurableSingletonClass W] [CompactSpace W] [OpensMeasurableSpace W] in
theorem opposite_chance {f g : ∀ n, Y n → Bool}
    (hu : Tendsto (fun n => (P n).uptake (fun y => ProbDist.dirac (f n y)) D.endpoint)
      atTop (𝓝 1))
    (hv : Tendsto (fun n => (P n).uptake (fun y => ProbDist.dirac (g n y)) D.endpoint)
      atTop (𝓝 0)) :
    Tendsto (fun n => ((P n).law D.endpoint).chance (fun y => f n y = true ∧ g n y = false))
      atTop (𝓝 1) := by
  have ht := hu.sub hv
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro n
    simp only [uptake, ← ProbDist.expect_sub, ProbDist.chance]
    apply ProbDist.expect_mono
    intro y
    rcases Bool.eq_false_or_eq_true (f n y) with hf|hf <;>
      rcases Bool.eq_false_or_eq_true (g n y) with hg|hg <;>
      simp [ProbDist.dirac_apply, hf, hg]
  intro n
  refine ((P n).law D.endpoint).expect_mono (g := fun _ => 1) ?_ |>.trans_eq
    (((P n).law D.endpoint).expect_const 1)
  intro y
  split <;> norm_num

theorem posterior_conflict (he : EndpointScale P D.endpoint K T)
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (hc : Tendsto C atTop atTop)
    (hs : Tendsto (fun n => C n * laplaceScale l m (T n)) atTop atTop)
    (hq : 0 < ν.real {D.endpoint})
    (ht : Tendsto (fun n => (P n).optimalRisk ν (D.regret (C n))) atTop (𝓝 0)) :
    Tendsto (fun n => ((P n).law D.endpoint).chance (fun y =>
      (P n).posteriorAction ν (D.regret (C n)) y = true ∧
      (P n).posteriorAction π (D.regret (C n)) y = false)) atTop (𝓝 1) := by
  let f (μ : Measure W) (n : ℕ) := (P n).posteriorAction μ (D.regret (C n))
  let q (μ : Measure W) (n : ℕ) (y : Y n) : ProbDist Bool ℝ := ProbDist.dirac (f μ n y)
  have h (μ : Measure W) (n : ℕ) : D.ruleRisk (P n) μ (q μ n) (C n) =
      (P n).optimalRisk μ (D.regret (C n)) := D.mixed_optimum _ _ _
  refine D.opposite_chance (P := P) (f := f ν) (g := f π)
    (D.uptake_of_learning P ν (q ν) hq (ht.congr fun n => (h ν n).symm)) ?_
  refine D.abstain_of_bounded he hv hc hs (d := q π)
    (b := π.real {D.endpoint} * D.safe D.endpoint + 1) ?_
  filter_upwards [(D.safe_integral π hc).eventually (gt_mem_nhds
    (lt_add_one (π.real {D.endpoint} * D.safe D.endpoint)))] with n hn
  rw [h]
  exact (D.risk_le_safe _ _ _).trans hn.le

end PricedChoice

end Rati.SLT.LawFamily
