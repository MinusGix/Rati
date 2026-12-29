/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeSimulation
import RatiSLTExamples.PartialLearning

/-! # A late stopping decision with vanishing probes

Power probes have the same identification threshold along every
sequence of observation horizons past the stopping coin. At and
below the threshold, replacing each inconclusive history by a
silence symbol has asymptotic deficiency one quarter.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {α : ℝ}

theorem delayed_power_vanishes (ha : 0 < α) (k : ℕ) (s : Stream) :
    Tendsto (fun i => ((powerPlan α).delayedStop k).pick i (history coord i s))
      atTop (𝓝 0) := by
  have h : Tendsto (fun i => decay α (i + 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  by_cases hs : s k = true
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with i hi
    rw [delayed_after _ hi, ite_eq_left hs]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop k] with i hi
  rw [delayed_after _ hi, ite_eq_right hs]
  rfl

theorem delayed_power_perfect_iff (ha : 0 ≤ α) (huv : u ≠ v) {N : ℕ → ℕ}
    (hn : ∀ᶠ k in atTop, k ≤ N k) :
    Channel.LimitExperiment
      (fun k => let G := (powerPlan α).delayedStop k
        G.pairChannel u G v (N k)) Channel.id ↔ α ≤ 1 / 2 := by
  rw [powerPlan, delayed_equivalent _ _ _ hn, perfect_limit_iff]
  exact ((pair_risk_zero_iff (t := 1 / 2) (by norm_num)).symm.trans
    (power_tests_iff ha huv (by norm_num)))

theorem delayed_power_loss (ha : α ∈ Ioc (0 : ℝ) (1 / 2)) (huv : u ≠ v)
    {N : ℕ → ℕ} (hn : ∀ᶠ k in atTop, k ≤ N k) :
    let G := fun k => (powerPlan α).delayedStop k
    (∀ k, (G k).commonMass u (G k) v = 1 / 2) ∧
    Channel.LimitExperiment (fun k => (G k).pairChannel u (G k) v (N k)) Channel.id ∧
      Tendsto (fun k => ((G k).overlapReport u (G k) v).deficiency
        ((G k).pairChannel u (G k) v (N k))) atTop (𝓝 (1 / 4)) :=
  ⟨delayed_commonMass (power_bounded ha.1.le) (power_fair ha.2) huv,
    delayed_diagonal (power_bounded ha.1.le) (power_fair ha.2) huv hn⟩

end Rati.SLT.DiscountProbe.ProbePlan
