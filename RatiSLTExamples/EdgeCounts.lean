/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalCounts
import RatiSLTExamples.EdgeDecisions

/-! # Critical probes, coverage and preference under different priors

At each time, the posterior sign under one two-point prior
equals a price test for the square loss under another. Varying
the prior odds traces the full price curve on the same history.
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
open Fisher Tube

theorem pair_cost_decreasing (hu : u ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (Edge.cost (pair 1 u) |u|) (Icc 0 1) := by
  have hh := (abs_of_pos hu.1).trans_lt hu.2
  apply cost_decreasing (abs_pos.mpr hu.1.ne')
  · rw [pair_outer zero_le_one hh]
    exact zero_lt_one
  rw [pair_edge zero_le_one hh, abs_of_pos hu.1]
  exact div_pos zero_lt_one hu.1

/-- Exact agreement, including ties, on every finite record. -/
theorem sign_eq_deploy (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (hu : u ∈ Ioo (0 : ℝ) 1) (ha : 1 < a) (n : ℕ) :
    H.latentReport X ω (pair a (-u)) id n < 0 ↔
      H.latentLoss X ω (pair 1 u) n < Edge.cost (pair 1 u) |u| a⁻¹ := by
  have hh := (abs_of_pos hu.1).trans_lt hu.2
  have hp := zero_lt_one.trans ha
  have hm : a⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨(inv_pos.mpr hp).le, (inv_lt_one_of_one_lt₀ ha).le⟩
  have hq : H.radialMass u X ω n ∈ Icc (0 : ℝ) 1 := Fisher.share_mem _ _ hh.le n
  change _ ↔ H.latentReport X ω (pair 1 u) (fun x => x ^ 2) n < _
  rw [negative_iff H X ω hp hu, pair_path H X ω zero_le_one hh hu.1.ne' rfl,
    ← Edge.cost, (pair_cost_decreasing hu).lt_iff_gt hq hm,
    ← one_div, div_lt_iff₀' hp]

theorem StableSignal.prior_curves (h : H.StableSignal u X ω)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hg : BoundedGain (fun i => H.timePath X i ω)) (F : ℝ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a > (1 : ℝ), Tendsto
      (fraction count (fun i => H.latentReport X ω (pair a (-u)) id i < 0) ∘ φ)
      atTop (𝓝 (F a))) ↔
      ∃ r ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
        ∀ a > (1 : ℝ), F a = NormalRank.cutoff r v a⁻¹ := by
  have hh := (abs_of_pos hu.1).trans_lt hu.2
  have ho : 0 < outerMass (pair 1 u) |u| := by rw [pair_outer zero_le_one hh]; exact zero_lt_one
  have hr := h.cost_response hh hu.1.ne' ho
  have hc := hr.count_curves (h.radial_stable hh hu.1.ne') h.clock hg
    (pair_cost_decreasing hu) (fun p => F p⁻¹)
  have he (a : ℝ) (ha : 1 < a) :
      (fun i => H.latentReport X ω (pair a (-u)) id i < 0) =
        (fun i => H.latentLoss X ω (pair 1 u) i < Edge.cost (pair 1 u) |u| a⁻¹) :=
    funext fun i => propext (sign_eq_deploy H X ω hu ha i)
  have hi (a : ℝ) (ha : 1 < a) : a⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans ha), inv_lt_one_of_one_lt₀ ha⟩
  constructor
  · rintro ⟨φ, hφ, ht⟩
    have hd : NormalRank.CountCurve (H.latentLoss X ω (pair 1 u)) (Edge.cost (pair 1 u) |u|)
        (fun p => F p⁻¹) := by
      refine ⟨φ, hφ, fun p hp => ?_⟩
      have ha := (one_lt_inv₀ hp.1).mpr hp.2
      have hl := ht _ ha
      rwa [he _ ha, inv_inv] at hl
    obtain ⟨r, hr, v, hv, hy⟩ := hc.mp hd
    exact ⟨r, hr, v, hv, fun a ha => by simpa only [inv_inv] using hy _ (hi a ha)⟩
  rintro ⟨r, hr, v, hv, hy⟩
  obtain ⟨φ, hφ, ht⟩ := hc.mpr ⟨r, hr, v, hv, fun p hp => by
    simpa only [inv_inv] using hy _ ((one_lt_inv₀ hp.1).mpr hp.2)⟩
  refine ⟨φ, hφ, fun a ha => ?_⟩
  rw [he _ ha]
  simpa only [inv_inv] using ht _ (hi a ha)

theorem half_deploy (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    H.latentReport X ω (pair 4 (-(1 / 2))) id n < 0 ↔
      H.latentLoss X ω (pair 1 (1 / 2)) n < 3 / 4 := by
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  rw [sign_eq_deploy H X ω hu (by norm_num : (1 : ℝ) < 4)]
  rw [cost, pair_report zero_le_one (by norm_num : |(1 : ℝ) / 2| < 1)]
  norm_num

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem critical_stable (hu : |u| ≤ 1) (hx : Follows P criticalPlan u X) :
    ∀ᵐ ω ∂P, criticalPlan.StableSignal u X ω := by
  filter_upwards [hx.ae_stable_signal (power_bounded (by norm_num)) hu] with ω hh
  exact hh (power_grows (by norm_num) X ω)

/-- Nominal 95 percent coverage in Fisher time and every subsequential
frequency under ordinary counts, on the same records. -/
theorem critical_coverage_counts (hu : |u| < 1) (hx : Follows P criticalPlan u X) :
    ∀ᵐ ω ∂P, ∀ f, LocalPrior f u →
      let covered := fun i => criticalPlan.credibility X ω f (Iic u) i ∈ Icc (1 / 40) (39 / 40)
      Tendsto (fraction (criticalPlan.fisherStep u X ω) covered) atTop (𝓝 (19 / 20)) ∧
        AllFrequencies count covered := by
  filter_upwards [critical_stable hu.le hx, critical_coverage hu hx] with ω h hc f hf
  exact ⟨hc f hf, h.coverage_counts hu (critical_gain X ω) hf (by norm_num) (by norm_num)
    (by norm_num)⟩

theorem critical_edge_counts (hx : Follows P criticalPlan (1 / 2) X) :
    ∀ᵐ ω ∂P,
      let deploy := fun i => criticalPlan.latentLoss X ω (pair 1 (1 / 2)) i < 3 / 4
      Tendsto (fraction (criticalPlan.fisherStep (1 / 2) X ω) deploy) atTop (𝓝 (3 / 4)) ∧
        AllFrequencies count deploy ∧
        ∀ c, MapClusterPt c atTop (mean count (criticalPlan.latentLoss X ω (pair 1 (1 / 2)))) ↔
          c ∈ Icc (1 / 2 : ℝ) 1 := by
  filter_upwards [critical_stable (by norm_num) hx] with ω h
  have hu : |(1 : ℝ) / 2| < 1 := by norm_num
  have hn : (1 : ℝ) / 2 ≠ 0 := by norm_num
  have ho : 0 < outerMass (pair 1 (1 / 2)) |1 / 2| := by
    rw [pair_outer zero_le_one hu]
    exact zero_lt_one
  have he : 0 < edgeMass (pair 1 (1 / 2)) |1 / 2| := by
    rw [pair_edge zero_le_one hu]
    norm_num
  have hg := critical_gain X ω
  have hp : (1 / 4 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hd := h.deployment_counts hu hg hn ho he hp
  have hv : cost (pair 1 (1 / 2)) |1 / 2| (1 / 4) = 3 / 4 := by
    rw [cost, pair_report zero_le_one hu]
    norm_num
  rw [hv] at hd
  refine ⟨(half_cost h.toNormalSignal).2.1, hd, fun c => ?_⟩
  rw [h.average_cost hu hg hn ho, cost, pair_report zero_le_one hu, pair_report zero_le_one hu]
  norm_num

end Rati.SLT.DiscountProbe.ProbePlan
