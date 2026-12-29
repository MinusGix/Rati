/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalLaws
import RatiSLTExamples.PowerClock

/-! # Which empirical distributions are possible under power decay?

Below critical decay any law carried by the attainable reports can
occur at every attainable current report. At the critical exponent
the law is forced to be the point mass at that report.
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
variable {ρ : ProbabilityMeasure ℝ} {φ : ℕ → ℕ}
variable {α : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace.SeparableSpace E]

def ReportLimits (α : ℝ) (K : Set E) (a : E) (ν : ProbabilityMeasure E) :=
  a ∈ K ∧ if α = 1 / 2 then ν = pointLaw a else carried K ν

section
variable (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (h : (powerPlan α).SupportedSignal u X ω)
include ha h

theorem power_report_laws {Y : ℕ → E} {G : ℝ → E}
    (hr : Response ((powerPlan α).fisherStep u X ω) ((powerPlan α).referenceRank u X ω) Y G)
    (x : E) (η : ProbabilityMeasure E) :
    MapClusterPt (x, η) atTop (fun n => (Y n, countLaw Y n)) ↔
      ReportLimits α (G '' Icc (0 : ℝ) 1) x η := by
  unfold ReportLimits
  rcases ha.2.eq_or_lt with hh | hh
  · subst α
    rw [ite_eq_left rfl]
    exact hr.slow_laws h.reference_stable h.clock (critical_gain X ω)
  rw [ite_eq_right hh.ne]
  exact hr.full_laws (h.reference_laws (power_profile ⟨ha.1, hh⟩ h))

variable (hu : |u| < 1)
include hu

theorem power_truth_laws (hf : LocalPrior f u) (p : ℝ) (ρ : ProbabilityMeasure ℝ) :
    let Y := (powerPlan α).credibility X ω f (Iic u)
    MapClusterPt (p, ρ) atTop (fun n => (Y n, countLaw Y n)) ↔
      ReportLimits α (Icc (0 : ℝ) 1) p ρ := by
  simpa only [image_id] using power_report_laws ha h (h.truth_response hu hf) p ρ

variable (hn : u ≠ 0) [IsFiniteMeasure μ] (ho : 0 < outerMass μ |u|)
include hn ho

theorem power_cost_laws (c : ℝ) (ρ : ProbabilityMeasure ℝ) :
    let Y := (powerPlan α).latentLoss X ω μ
    MapClusterPt (c, ρ) atTop (fun n => (Y n, countLaw Y n)) ↔
      ReportLimits α (Icc (Edge.cost μ |u| 1) (Edge.cost μ |u| 0)) c ρ := by
  have he : Edge.cost μ |u| '' Icc (0 : ℝ) 1 =
      Icc (Edge.cost μ |u| 1) (Edge.cost μ |u| 0) :=
    Set.ext (cost_range (abs_pos.mpr hn) ho)
  dsimp only
  rw [← he, ReportLimits]
  have hr := h.cost_response hu hn ho
  rcases ha.2.eq_or_lt with hh | hh
  · subst α
    rw [ite_eq_left rfl]
    exact hr.slow_laws (h.radial_stable hu hn) h.clock (critical_gain X ω)
  rw [ite_eq_right hh.ne]
  exact hr.full_laws (h.radial_laws hu hn (power_profile ⟨ha.1, hh⟩ h))

theorem power_joint_laws (hf : LocalPrior f u) (x : ℝ × ℝ) (η : ProbabilityMeasure (ℝ × ℝ)) :
    let Y := fun n => ((powerPlan α).credibility X ω f (Iic u) n, (powerPlan α).latentLoss X ω μ n)
    let G := fun t => (t, Edge.cost μ |u| (radialIndex u t))
    MapClusterPt (x, η) atTop (fun n => (Y n, countLaw Y n)) ↔
      ReportLimits α (G '' Icc (0 : ℝ) 1) x η :=
  power_report_laws ha h (h.truth_cost_response hu hn hf ho) x η

end

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem power_laws (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (hu : |u| < 1)
    (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, ∀ f, LocalPrior f u → ∀ p ρ,
      let Y := (powerPlan α).credibility X ω f (Iic u)
      MapClusterPt (p, ρ) atTop (fun n => (Y n, countLaw Y n)) ↔
        ReportLimits α (Icc (0 : ℝ) 1) p ρ := by
  filter_upwards [power_support ha hu.le hx] with ω h f hf
  exact power_truth_laws ha h hu hf

theorem half_laws (ha : α ∈ Icc (0 : ℝ) (1 / 2))
    (hx : Follows P (powerPlan α) (1 / 2) X) :
    ∀ᵐ ω ∂P, ∀ c ρ,
      let Y := (powerPlan α).latentLoss X ω (pair 1 (1 / 2))
      MapClusterPt (c, ρ) atTop (fun n => (Y n, countLaw Y n)) ↔
        ReportLimits α (Icc (1 / 2 : ℝ) 1) c ρ := by
  filter_upwards [power_support ha (by norm_num) hx] with ω h c ρ
  have hu : |(1 : ℝ) / 2| < 1 := by norm_num
  have ho : 0 < outerMass (pair 1 (1 / 2)) |1 / 2| := by
    rw [pair_outer zero_le_one hu]
    exact zero_lt_one
  have ht := power_cost_laws ha h hu (by norm_num) ho c ρ
  rw [cost, pair_report zero_le_one hu, pair_report zero_le_one hu] at ht
  norm_num at ht
  exact ht

end Rati.SLT.DiscountProbe.ProbePlan
