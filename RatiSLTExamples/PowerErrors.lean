/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DeploymentError
import RatiSLTExamples.PowerCurves

/-! # How inaccurate can the ordinary deployment curve be?

A single observation history works for all priors, current ranks and
error levels. With equal prior mass at one half and one, a current
cost approaching three quarters identifies the limiting worst error
at critical decay, while any error is possible below it.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open ProductModel ProductModel.Edge ScaleIdentity
variable {μ ν : Measure ℝ} {f g : ℝ → ℝ} {p c : ℝ}
open Fisher Tube
variable {w : ℕ → ℝ}
variable {a β : ℝ}
variable {ι : Type*} {M : ι → Measure ℝ} {F : ℝ → ℝ}
open NormalRank
variable {α : ℝ}

section
variable (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (h : (powerPlan α).SupportedSignal u X ω)
  (hu : |u| < 1) (hn : u ≠ 0) [IsFiniteMeasure μ]
  (ho : 0 < outerMass μ |u|) (he : 0 < edgeMass μ |u|)
include ha h hu hn ho he

theorem power_errors_iff (p d : ℝ) :
    MapClusterPt (p, d) atTop (fun n => ((powerPlan α).radialMass u X ω n,
      (powerPlan α).deploymentError u X ω μ n)) ↔
      p ∈ Icc (0 : ℝ) 1 ∧ if α = 1 / 2 then d = farthest p else d ∈ Icc (0 : ℝ) 1 := by
  rcases ha.2.eq_or_lt with hh | hh
  · subst α
    rw [ite_eq_left rfl]
    exact h.slow_errors hu hn ho he (critical_gain X ω)
  rw [ite_eq_right hh.ne]
  exact h.full_errors hu hn ho he (power_profile ⟨ha.1, hh⟩ h)

theorem power_cost_errors (hp : p ∈ Icc (0 : ℝ) 1) (d : ℝ) :
    MapClusterPt (Edge.cost μ |u| p, d) atTop (fun n => ((powerPlan α).latentLoss X ω μ n,
      (powerPlan α).deploymentError u X ω μ n)) ↔
      if α = 1 / 2 then d = farthest p else d ∈ Icc (0 : ℝ) 1 := by
  rw [h.error_report hu hn ho]
  constructor
  · rintro ⟨x, hx, hx', hl⟩
    obtain rfl := (cost_decreasing (abs_pos.mpr hn) ho he).injOn hx hp hx'
    exact ((power_errors_iff ha h hu hn ho he x d).mp hl).2
  intro hl
  exact ⟨p, hp, rfl, (power_errors_iff ha h hu hn ho he p d).mpr ⟨hp, hl⟩⟩

theorem power_error_range (d : ℝ) :
    MapClusterPt d atTop ((powerPlan α).deploymentError u X ω μ) ↔
      d ∈ Icc (if α = 1 / 2 then (1 / 2 : ℝ) else 0) 1 := by
  rcases ha.2.eq_or_lt with hh | hh
  · subst α
    rw [ite_eq_left rfl]
    exact (h.cost_response hu hn ho).stable_errors (h.radial_stable hu hn) h.clock
      (critical_gain X ω) (cost_decreasing (abs_pos.mpr hn) ho he)
  rw [ite_eq_right hh.ne]
  constructor
  · intro hd
    obtain ⟨φ, _, ht⟩ := hd.tendsto_subseq
    exact isClosed_Icc.mem_of_tendsto ht
      (Eventually.of_forall fun n => discrepancy_mem _ _ (φ n))
  intro hd
  have ht := power_errors_iff ha h hu hn ho he 0 d
  rw [ite_eq_right hh.ne] at ht
  obtain ⟨φ, hφ, hl⟩ := (ht.mpr ⟨left_mem_Icc.mpr zero_le_one, hd⟩).tendsto_subseq
  exact MapClusterPt.of_comp hφ.tendsto_atTop hl.snd_nhds.mapClusterPt

end

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem power_errors (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (hu : |u| < 1) (hn : u ≠ 0)
    (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ → 0 < outerMass μ |u| → 0 < edgeMass μ |u| →
      ∀ p d, MapClusterPt (p, d) atTop (fun n => ((powerPlan α).radialMass u X ω n,
        (powerPlan α).deploymentError u X ω μ n)) ↔
        p ∈ Icc (0 : ℝ) 1 ∧ if α = 1 / 2 then d = farthest p else d ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [power_support ha hu.le hx] with ω h μ hm ho he
  exact power_errors_iff ha h hu hn ho he

theorem critical_errors (hu : |u| < 1) (hn : u ≠ 0) (hx : Follows P criticalPlan u X) :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ → 0 < outerMass μ |u| → 0 < edgeMass μ |u| →
      TendstoUniformlyOn (fun n t => fraction (criticalPlan.fisherStep u X ω)
        (fun i => criticalPlan.deploymentError u X ω μ i ≤ t) n) (fun t => 2 * t - 1)
        atTop (Icc (1 / 2 : ℝ) 1) := by
  filter_upwards [critical_stable hu.le hx] with ω h μ hm ho he
  exact h.slow_error_frequencies hu hn ho he (critical_gain X ω)

theorem half_errors (ha : α ∈ Icc (0 : ℝ) (1 / 2))
    (hx : Follows P (powerPlan α) (1 / 2) X) :
    ∀ᵐ ω ∂P, ∀ d : ℝ, MapClusterPt ((3 / 4 : ℝ), d) atTop
      (fun n => ((powerPlan α).latentLoss X ω (pair 1 (1 / 2)) n,
        (powerPlan α).deploymentError (1 / 2) X ω (pair 1 (1 / 2)) n)) ↔
      if α = 1 / 2 then d = 3 / 4 else d ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [power_support ha (by norm_num) hx] with ω h d
  have hu : |(1 : ℝ) / 2| < 1 := by norm_num
  have ho : 0 < outerMass (pair 1 (1 / 2)) |1 / 2| := by
    rw [pair_outer zero_le_one hu]
    exact zero_lt_one
  have he : 0 < edgeMass (pair 1 (1 / 2)) |1 / 2| := by
    rw [pair_edge zero_le_one hu]
    norm_num
  have ht := power_cost_errors ha h hu (by norm_num) ho he
    (show (1 / 4 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) d
  rw [cost, pair_report zero_le_one hu, farthest] at ht
  norm_num at ht
  exact ht

end Rati.SLT.DiscountProbe.ProbePlan
