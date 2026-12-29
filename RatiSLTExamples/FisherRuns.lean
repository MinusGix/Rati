/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalRuns
import RatiSLTExamples.EdgeCounts

/-! # Four ways of sampling the same prefix sequence

For every power schedule up to and including the critical exponent,
only the logarithmic Fisher weighting among these four yields the
nominal long-run coverage. The other three give all subsequential
frequencies, even with constant probes.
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
open Fisher Tube
variable {w : ℕ → ℝ}
variable {J : ProbePlan}
variable {α : ℝ}

/-- A decision observed by count, squared probe, Fisher information
and logarithmic Fisher information respectively. -/
structure FourFrequencies (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω)
    (P : ℕ → Prop) (x : ℝ) : Prop where
  ordinary : AllFrequencies count P
  strength : AllFrequencies (H.infoStep X ω) P
  fisher : AllFrequencies ((H.fisherPlan u).infoStep X ω) P
  logarithmic : Tendsto (fraction (H.fisherStep u X ω) P) atTop (𝓝 x)

namespace SupportedSignal
variable (h : H.SupportedSignal u X ω) (hu : |u| < 1) (hd : Antitone (H.infoStep X ω))
include h hu hd

theorem coverage_four (hf : LocalPrior f u) (hl : 0 < l) (hr : r ≤ 1) (hle : l < r) :
    H.FourFrequencies u X ω (fun i => H.credibility X ω f (Iic u) i ∈ Icc l r) (r - l) :=
  ⟨h.probe_runs.coverage_all hu (h.probe_runs.counts hd) hf hl hr hle,
    h.probe_runs.coverage_all hu h.probe_runs.increments hf hl hr hle,
    h.fisher_runs.coverage_all hu h.fisher_runs.increments hf hl hr hle,
    h.coverage hu hf ⟨hl.le, hle.le.trans hr⟩ ⟨hl.le.trans hle.le, hr⟩ hle.le⟩

theorem deploy_four [IsFiniteMeasure μ] (hn : u ≠ 0) (ho : 0 < outerMass μ |u|)
    (he : 0 < edgeMass μ |u|) (hp : p ∈ Ioo (0 : ℝ) 1) :
    H.FourFrequencies u X ω (fun i => H.latentLoss X ω μ i < Edge.cost μ |u| p) (1 - p) :=
  ⟨h.probe_runs.deployment_all hu (h.probe_runs.counts hd) hn ho he hp,
    h.probe_runs.deployment_all hu h.probe_runs.increments hn ho he hp,
    h.fisher_runs.deployment_all hu h.fisher_runs.increments hn ho he hp,
    (h.deployment_curve hu hn ho he).tendsto_at (Ioo_subset_Icc_self hp)⟩

theorem negative_four (hp : 0 < u) {a : ℝ} (ha : 1 < a) :
    H.FourFrequencies u X ω (fun i => H.latentReport X ω (pair a (-u)) id i < 0) (1 - a⁻¹) := by
  have hv : u ∈ Ioo (0 : ℝ) 1 := ⟨hp, (le_abs_self _).trans_lt hu⟩
  have ho : 0 < outerMass (pair 1 u) |u| := by rw [pair_outer zero_le_one hu]; exact zero_lt_one
  have he : 0 < edgeMass (pair 1 u) |u| := by
    rw [pair_edge zero_le_one hu, abs_of_pos hp]
    exact div_pos zero_lt_one hp
  simp_rw [sign_eq_deploy H X ω hv ha]
  exact h.deploy_four hu hd hp.ne' ho he
    ⟨inv_pos.mpr (zero_lt_one.trans ha), inv_lt_one_of_one_lt₀ ha⟩

end SupportedSignal

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem power_support (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (hu : |u| ≤ 1)
    (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, (powerPlan α).SupportedSignal u X ω := by
  filter_upwards [hx.ae_supported_signal (power_bounded ha.1) hu] with ω hh
  exact hh (power_grows ha.2 X ω)

theorem power_coverage (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (hu : |u| < 1)
    (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, ∀ f, LocalPrior f u → (powerPlan α).FourFrequencies u X ω
      (fun i => (powerPlan α).credibility X ω f (Iic u) i ∈ Icc (1 / 40) (39 / 40)) (19 / 20) := by
  filter_upwards [power_support ha hu.le hx] with ω h f hf
  rw [show (19 : ℝ) / 20 = 39 / 40 - 1 / 40 by norm_num]
  exact h.coverage_four hu (power_decreasing ha.1 X ω) hf (by norm_num) (by norm_num)
    (by norm_num)

theorem power_preference (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, ∀ a > (1 : ℝ), (powerPlan α).FourFrequencies u X ω
      (fun i => (powerPlan α).latentReport X ω (pair a (-u)) id i < 0) (1 - a⁻¹) := by
  have hh := (abs_of_pos hu.1).trans_lt hu.2
  filter_upwards [power_support ha hh.le hx] with ω h a hp
  exact h.negative_four hh (power_decreasing ha.1 X ω) hu.1 hp

end Rati.SLT.DiscountProbe.ProbePlan
