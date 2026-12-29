/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorCurves
import RatiSLTExamples.PowerClock
import Rati.Learning.RankAgreement

/-! # A change in possible deployment curves at the critical exponent

The probability-one history set works for every finite prior with mass
at and above the edge, and every target curve. Uniform agreement with
the logarithmic prediction along a subsequence detects the exponent.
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
variable {a β : ℝ}
variable {ι : Type*} {M : ι → Measure ℝ} {F : ℝ → ℝ}
variable {α : ℝ}
open NormalRank

def PowerShares (α : ℝ) (F : ℝ → ℝ) :=
  if α = 1 / 2 then
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ Ioo (0 : ℝ) 1, F p = cutoff r v p
  else PriceShares F

section
variable (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (h : (powerPlan α).SupportedSignal u X ω)
  (hu : |u| < 1) (hn : u ≠ 0) [IsFiniteMeasure μ]
  (ho : 0 < outerMass μ |u|) (he : 0 < edgeMass μ |u|)
include ha h hu hn ho he

theorem power_deployment_iff (F : ℝ → ℝ) :
    CountCurve ((powerPlan α).latentLoss X ω μ) (Edge.cost μ |u|) F ↔ PowerShares α F := by
  unfold PowerShares
  rcases ha.2.eq_or_lt with hh | hh
  · subst α
    rw [ite_eq_left rfl]
    exact h.deployment_curves hu (critical_gain X ω) hn ho he F
  rw [ite_eq_right hh.ne]
  exact h.full_deployment hu hn (power_profile ⟨ha.1, hh⟩ h) ho he

theorem power_agreement_iff :
    UniformAgreement ((powerPlan α).latentLoss X ω μ) (Edge.cost μ |u|) ↔ α < 1 / 2 := by
  rw [agreement_iff (cost_decreasing (abs_pos.mpr hn) ho he),
    power_deployment_iff ha h hu hn ho he, PowerShares]
  split
  · rename_i hh
    exact iff_of_false (by rintro ⟨r, _, v, _, hy⟩; exact cutoff_obstruction r v hy)
      (not_lt.mpr hh.ge)
  rename_i hh
  exact iff_of_true reference_shares (lt_of_le_of_ne ha.2 hh)

end

/-- The same ordinary count classification when varying prior odds
instead of a price, parametrized by reciprocal odds. -/
theorem power_prior_curves (ha : α ∈ Icc (0 : ℝ) (1 / 2))
    (h : (powerPlan α).SupportedSignal u X ω) (hu : u ∈ Ioo (0 : ℝ) 1) (F : ℝ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p ∈ Ioo (0 : ℝ) 1,
      Tendsto (fraction count (fun i =>
        (powerPlan α).latentReport X ω (pair p⁻¹ (-u)) id i < 0) ∘ φ) atTop (𝓝 (F p))) ↔
      PowerShares α F := by
  have hh := (abs_of_pos hu.1).trans_lt hu.2
  have ho : 0 < outerMass (pair 1 u) |u| := by rw [pair_outer zero_le_one hh]; exact zero_lt_one
  have he : 0 < edgeMass (pair 1 u) |u| := by
    rw [pair_edge zero_le_one hh, abs_of_pos hu.1]
    exact div_pos zero_lt_one hu.1
  rw [← power_deployment_iff ha h hh hu.1.ne' ho he, CountCurve]
  refine exists_congr fun φ => and_congr_right fun _ => forall_congr' fun p =>
    forall_congr' fun hp => ?_
  have heq (i : ℕ) := sign_eq_deploy (powerPlan α) X ω hu ((one_lt_inv₀ hp.1).mpr hp.2) i
  simp only [heq, inv_inv]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem power_curves (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (hu : |u| < 1) (hn : u ≠ 0)
    (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ → 0 < outerMass μ |u| → 0 < edgeMass μ |u| →
      (∀ F, CountCurve ((powerPlan α).latentLoss X ω μ) (Edge.cost μ |u|) F ↔ PowerShares α F) ∧
      (UniformAgreement ((powerPlan α).latentLoss X ω μ) (Edge.cost μ |u|) ↔ α < 1 / 2) := by
  filter_upwards [power_support ha hu.le hx] with ω h μ hm ho he
  exact ⟨power_deployment_iff ha h hu hn ho he, power_agreement_iff ha h hu hn ho he⟩

end Rati.SLT.DiscountProbe.ProbePlan
