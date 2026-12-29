/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceVolume
import RatiSLT.ScreenedLearning

/-! # The price threshold at a prescribed miss probability

The weighted volume is evaluated at the confidence resolution.
One rule works for every price and prior satisfying the resulting
test. No endpoint atom is required when misses at the endpoint
are controlled explicitly.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SingularLearningTheory

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
variable {d : ∀ n, Y n → ProbDist Bool ℝ}

def Confident (P : ∀ n, LawFamily W (Y n)) (x : W) (U : ℕ → ℝ)
    (d : ∀ n, Y n → ProbDist Bool ℝ) : Prop :=
  ∀ᶠ n in atTop, 1 - (P n).uptake (d n) x ≤ exp (-U n)

theorem Confident.reliable (hd : Confident P x U d) (hu : Tendsto U atTop atTop) :
    Tendsto (fun n => (P n).uptake (d n) x) atTop (𝓝 1) := by
  have ht := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).const_sub 1
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (hd.mono fun _ h => sub_le_comm.mp h) (.of_forall fun n => ((P n).uptake_mem _ _).2)

namespace PricedChoice

variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] (D : PricedChoice W) {π : Measure W} [IsProbabilityMeasure π]
    {C : ℕ → ℝ} {l m : ℝ} (h : ConfidenceScale P D.endpoint K U R)

include h

theorem confidence_necessary (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (hc : Tendsto C atTop atTop) (hd : Confident P D.endpoint U d)
    (hr : Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => C n * laplaceScale l m (R n)) atTop (𝓝 0) := by
  let _ := (BoundedReport.of_continuous D.costly_continuous).finite_weight (π := π)
  obtain ⟨b, hb, hu⟩ := h.use_lower hv
  have ht := (D.weightedUse_of_learning P π d hc hr).div_const b
  rw [zero_div] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [h.precision.eventually laplaceScale_eventually_pos,
      hc.eventually (eventually_ge_atTop 0)] with n hn hp
    exact mul_nonneg hp hn.le
  filter_upwards [hu, hd, hc.eventually (eventually_ge_atTop 0)] with n hn he hp
  rw [le_div_iff₀' hb, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (hn (d n) he) hp

theorem confidence_rule :
    ∃ f : ∀ n, Y n → Bool, Confident P D.endpoint U (fun n y => ProbDist.dirac (f n y)) ∧
      ∀ (ν : Measure W) [IsProbabilityMeasure ν] (s t : ℝ) (C : ℕ → ℝ),
        HasLLCExponentsOn (weightedPrior ν D.costly) univ K s t → Tendsto C atTop atTop →
        (Tendsto (fun n => D.ruleRisk (P n) ν (fun y => ProbDist.dirac (f n y)) (C n))
          atTop (𝓝 0) ↔ Tendsto (fun n => C n * laplaceScale s t (R n)) atTop (𝓝 0)) := by
  obtain ⟨f, hf, hu⟩ := h.use_upper
  let e (n) (y : Y n) : ProbDist Bool ℝ := ProbDist.dirac (f n y)
  have he : Confident P D.endpoint U e := hf
  refine ⟨f, hf, ?_⟩
  intro ν _ s t C hv hc
  refine ⟨D.confidence_necessary h hv hc he, fun ht => ?_⟩
  let _ := (BoundedReport.of_continuous D.costly_continuous).finite_weight (π := ν)
  obtain ⟨b, _, hb⟩ := hu _ _ _ hv
  have hl := (D.risk_overhead ν hc (he.reliable h.confidence)).add (ht.const_mul b)
  rw [mul_zero, add_zero] at hl
  refine squeeze_zero' (.of_forall fun n => D.ruleRisk_nonneg _ _ _ _) ?_ hl
  filter_upwards [hb, hc.eventually (eventually_ge_atTop 0)] with n hn hp
  refine (D.rule_upper (P n) ν (e n) (C n)).trans ?_
  rw [add_right_comm, mul_left_comm b]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn hp)

theorem confidence_iff (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (hc : Tendsto C atTop atTop) :
    (∃ d : ∀ n, Y n → ProbDist Bool ℝ, Confident P D.endpoint U d ∧
      Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n)) atTop (𝓝 0)) ↔
      Tendsto (fun n => C n * laplaceScale l m (R n)) atTop (𝓝 0) := by
  refine ⟨fun ⟨_, hd, ht⟩ => D.confidence_necessary h hv hc hd ht, fun ht => ?_⟩
  obtain ⟨f, hf, hh⟩ := D.confidence_rule h
  exact ⟨_, hf, (hh π l m C hv hc).mpr ht⟩

end PricedChoice

end Rati.SLT.LawFamily
