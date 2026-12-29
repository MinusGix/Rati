/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EdgePair
import RatiSLTExamples.PosteriorRanks

/-! # Accurate signal estimates and permanently unsettled decisions

At signal 1/2, equal prior odds on rewards 1/2 and 1 give every
square cost between 1/2 and 1 as a subsequential limit. A negative
boundary reward with odds a > 1 gives a strict negative action
preference a fraction 1 − 1/a of logarithmic Fisher time.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open ProductModel ProductModel.Edge ScaleIdentity
variable {μ ν : Measure ℝ} {f g : ℝ → ℝ} {p c : ℝ}
variable {a x : ℝ}

theorem pair_path (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (ha : 0 ≤ a) (hu : |u| < 1) (hn : u ≠ 0) (hx : |x| = |u|) (g : ℝ → ℝ) (n : ℕ) :
    H.latentReport X ω (pair a x) g n =
      Edge.report (pair a x) |x| g (H.radialMass u X ω n) := by
  have he : x ≠ 0 := abs_pos.mp (hx.trans_gt (abs_pos.mpr hn))
  rw [latentReport, pair_exact (F := H.signalLikelihood X n ω) ha (hx.trans_lt hu) he
    (continuous_likelihood _ _) (likelihood_pos _ _)]
  have hh : radial (H.signalLikelihood X n ω) |x| = H.radialMass u X ω n := by
    rw [hx, signalLikelihood, ← Fisher.share_eq]
    rfl
  rw [hh]

theorem negative_iff (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (ha : 0 < a) (hu : u ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    H.latentReport X ω (pair a (-u)) id n < 0 ↔ 1 < a * H.radialMass u X ω n := by
  have hh : |u| < 1 := (abs_of_pos hu.1).trans_lt hu.2
  have hm : H.radialMass u X ω n ∈ Icc (0 : ℝ) 1 := Fisher.share_mem _ _ hh.le n
  have hv := (abs_neg u).trans (abs_of_pos hu.1)
  rw [pair_path H X ω ha.le hh hu.1.ne' (abs_neg u), pair_report ha.le (hv.trans_lt hu.2),
    hv, id_eq, id_eq, mul_neg, div_mul_cancel₀ _ hu.1.ne',
    div_lt_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hm.1 (div_pos ha hu.1).le)), zero_mul, mul_neg, ← sub_eq_add_neg,
    sub_neg, mul_comm]

theorem no_negative (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (ha : a ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    0 ≤ H.latentReport X ω (pair a (-u)) id n := by
  rw [← not_lt, negative_iff H X ω ha.1 hu, not_lt]
  have hm : H.radialMass u X ω n ∈ Icc (0 : ℝ) 1 :=
    Fisher.share_mem _ _ ((abs_of_pos hu.1).trans_le hu.2.le) n
  exact (mul_le_of_le_one_right ha.1.le hm.2).trans ha.2

namespace NormalSignal
variable (h : H.NormalSignal u X ω)
include h

theorem pair_response (ha : 0 ≤ a) (hu : |u| < 1) (hn : u ≠ 0) (hx : |x| = |u|) (g : ℝ → ℝ) :
    NormalRank.Response (H.fisherStep u X ω) (H.radialMass u X ω)
      (H.latentReport X ω (pair a x) g) (Edge.report (pair a x) |x| g) := by
  have ho : 0 < outerMass (pair a x) |x| := by
    rw [pair_outer ha (hx.trans_lt hu)]
    exact zero_lt_one
  refine ⟨h.weights, h.radial_rank hu hn, Fisher.share_mem _ _ hu.le,
    continuous_report ho _, ?_⟩
  simp only [pair_path H X ω ha hu hn hx, dist_self]
  exact tendsto_const_nhds

theorem signed_switches (hu : u ∈ Ioo (0 : ℝ) 1) (ha : 1 < a) :
    Tendsto (fraction (H.fisherStep u X ω) (fun i =>
      H.latentReport X ω (pair a (-u)) id i < 0)) atTop (𝓝 (1 - a⁻¹)) ∧
    (∃ᶠ i in atTop, H.latentReport X ω (pair a (-u)) id i < 0) ∧
    (∃ᶠ i in atTop, 0 < H.latentReport X ω (pair a (-u)) id i) := by
  have hp := zero_lt_one.trans ha
  have hm : a⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hp, inv_lt_one_of_one_lt₀ ha⟩
  have he := h.pair_response hp.le ((abs_of_pos hu.1).trans_lt hu.2) hu.1.ne' (abs_neg u) id
  have hd := signed_decreasing hp hu
  have ht := he.deployment hd (Ioo_subset_Icc_self hm)
  have hs := he.switches hd hm
  rw [signed_cut hp hu] at ht hs
  exact ⟨ht, hs⟩

end NormalSignal

/-- The same records drive both the square-cost decision and
the posterior sign decision, with different two-point priors. -/
theorem half_cost (h : H.NormalSignal (1 / 2) X ω) :
    (∀ c, MapClusterPt c atTop (H.latentLoss X ω (pair 1 (1 / 2))) ↔
      c ∈ Icc (1 / 2 : ℝ) 1) ∧
    Tendsto (fraction (H.fisherStep (1 / 2) X ω)
      (fun i => H.latentLoss X ω (pair 1 (1 / 2)) i < 3 / 4)) atTop (𝓝 (3 / 4)) ∧
    (∃ᶠ i in atTop, H.latentLoss X ω (pair 1 (1 / 2)) i < 3 / 4) ∧
    (∃ᶠ i in atTop, 3 / 4 < H.latentLoss X ω (pair 1 (1 / 2)) i) := by
  have hu : |(1 : ℝ) / 2| < 1 := by norm_num
  have hn : (1 : ℝ) / 2 ≠ 0 := by norm_num
  have ho : 0 < outerMass (pair 1 (1 / 2)) |1 / 2| := by
    rw [pair_outer zero_le_one hu]
    exact zero_lt_one
  have he : 0 < edgeMass (pair 1 (1 / 2)) |1 / 2| := by
    rw [pair_edge zero_le_one hu]
    norm_num
  have hp : (1 / 4 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have ht := (h.deployment_curve hu hn ho he).tendsto_at (Ioo_subset_Icc_self hp)
  have hs := h.switches hu hn ho he hp
  have hv : cost (pair 1 (1 / 2)) |1 / 2| (1 / 4) = 3 / 4 := by
    rw [cost, pair_report zero_le_one hu]
    norm_num
  rw [hv] at ht hs
  refine ⟨fun c => ?_, ?_, hs⟩
  · rw [h.cost_cluster hu hn ho, cost, pair_report zero_le_one hu, pair_report zero_le_one hu]
    norm_num
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at ht
  exact ht

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem critical_edges (hx : Follows P criticalPlan (1 / 2) X) :
    ∀ᵐ ω ∂P, (∀ c, MapClusterPt c atTop (criticalPlan.latentLoss X ω (pair 1 (1 / 2))) ↔
      c ∈ Icc (1 / 2 : ℝ) 1) ∧
      Tendsto (fraction (criticalPlan.fisherStep (1 / 2) X ω)
        (fun i => criticalPlan.latentLoss X ω (pair 1 (1 / 2)) i < 3 / 4)) atTop (𝓝 (3 / 4)) ∧
      ∀ a > (1 : ℝ), Tendsto (fraction (criticalPlan.fisherStep (1 / 2) X ω)
        (fun i => criticalPlan.latentReport X ω (pair a (-(1 / 2))) id i < 0))
        atTop (𝓝 (1 - a⁻¹)) := by
  filter_upwards [power_normal (by constructor <;> norm_num) (by norm_num) hx] with ω h
  exact ⟨(half_cost h).1, (half_cost h).2.1, fun a ha =>
    (h.signed_switches (by constructor <;> norm_num) ha).1⟩

end Rati.SLT.DiscountProbe.ProbePlan
