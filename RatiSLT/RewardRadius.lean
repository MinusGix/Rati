/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RadialSelection
import RatiSLT.RadiusAtom
import RatiSLT.RewardEdge

/-! # Nonzero signals for every finite reward prior

When the prior can reach beyond the signal, the radial posterior
rank controls the reward. Otherwise the cost tends to the largest
supported square, including when the model excludes the true signal.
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
variable {b : ℝ}

namespace SignalPath
variable (h : H.SignalPath u X ω) (hu : |u| ≤ 1)
  [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0) (hr : priorRadius μ ≤ |u|)
include h hu hμ hr

theorem radius_payoff (hg : Continuous g)
    (he : ∀ x ∈ (μ.restrict ProductModel.unitInterval).support,
      |x| = priorRadius μ → g x = c) :
    Tendsto (H.latentReport X ω μ g) atTop (𝓝 c) :=
  (h.radial hu).payoff hμ hr hg he

theorem radius_cost : Tendsto (H.latentLoss X ω μ) atTop (𝓝 (priorRadius μ ^ 2)) :=
  (h.radial hu).cost hμ hr

theorem radius_shell (ha : μ (ProductModel.unitInterval ∩ edge (priorRadius μ)) ≠ 0) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ g : ℝ → ℝ,
      AEStronglyMeasurable g (μ.restrict ProductModel.unitInterval) →
      (∀ᵐ x ∂μ.restrict ProductModel.unitInterval, |g x| ≤ 1) →
      |H.latentReport X ω μ g n -
        (∫ x in ProductModel.unitInterval ∩ edge (priorRadius μ), g x ∂μ) /
          μ.real (ProductModel.unitInterval ∩ edge (priorRadius μ))| < ε :=
  (h.radial hu).posterior_shell (priorRadius_mem hμ) hr
    ((reward_compact hμ).ae_le continuous_abs) ha

end SignalPath

theorem cluster_of_limit {Y : ℕ → ℝ} (ht : Tendsto Y atTop (𝓝 x)) (c : ℝ) :
    MapClusterPt c atTop Y ↔ c = x := by
  constructor
  · intro hh
    obtain ⟨φ, hφ, he⟩ := hh.tendsto_subseq
    exact tendsto_nhds_unique he (ht.comp hφ.tendsto_atTop)
  rintro rfl
  exact ht.mapClusterPt

namespace NormalSignal
variable (h : H.NormalSignal u X ω) (hn : u ≠ 0)
  [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
include h hn hμ

theorem radius_limits (c : ℝ) :
    MapClusterPt c atTop (H.latentLoss X ω μ) ↔
      if |u| < priorRadius μ then c ∈ Icc (Edge.cost μ |u| 1) (Edge.cost μ |u| 0)
      else c = priorRadius μ ^ 2 := by
  split
  · next hr =>
      exact h.cost_cluster (hr.trans_le (priorRadius_mem hμ).2) hn
        ((outer_radius_iff hμ (abs_pos.mpr hn)).mpr hr) c
  next hr => exact cluster_of_limit (h.radius_cost h.valid hμ (not_lt.mp hr)) c

theorem radius_limit_iff (c : ℝ) :
    Tendsto (H.latentLoss X ω μ) atTop (𝓝 c) ↔
      if |u| < priorRadius μ then
        μ (edge |u| ∩ ProductModel.unitInterval) = 0 ∧ Edge.cost μ |u| 0 = c
      else priorRadius μ ^ 2 = c := by
  split
  · next hr =>
      exact h.cost_limit_iff (hr.trans_le (priorRadius_mem hμ).2) hn
        ((outer_radius_iff hμ (abs_pos.mpr hn)).mpr hr) c
  next hr =>
    have ht := h.radius_cost h.valid hμ (not_lt.mp hr)
    exact ⟨fun hh => tendsto_nhds_unique ht hh, fun he => he ▸ ht⟩

theorem radius_converges :
    (∃ c, Tendsto (H.latentLoss X ω μ) atTop (𝓝 c)) ↔
      priorRadius μ ≤ |u| ∨ μ (edge |u| ∩ ProductModel.unitInterval) = 0 := by
  by_cases hr : |u| < priorRadius μ
  · simp only [h.radius_limit_iff hn hμ, ite_eq_left hr, hr.not_ge, false_or]
    exact ⟨fun ⟨_, hm, _⟩ => hm, fun hm => ⟨_, hm, rfl⟩⟩
  exact iff_of_true ⟨_, h.radius_cost h.valid hμ (not_lt.mp hr)⟩ (Or.inl (not_lt.mp hr))

end NormalSignal
end Rati.SLT.DiscountProbe.ProbePlan
