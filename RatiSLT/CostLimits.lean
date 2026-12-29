/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardRadius
import RatiSLT.AdaptivePrior

/-! # When does posterior square cost fail to settle?

For a fixed signal and bounded feedback plan, a single event of
probability one works for every finite reward prior. Diverging
information, a nonzero signal, mass on its boundary and mass
beyond it are jointly necessary and sufficient for nonconvergence.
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

def zeroCost (μ : Measure ℝ) :=
  (∫ x in ProductModel.unitInterval, |x| ∂μ) / (inverseMass μ).toReal

def limitingCosts (μ : Measure ℝ) (u : ℝ) : Set ℝ :=
  if u = 0 then {zeroCost μ}
  else if |u| < priorRadius μ then Icc (Edge.cost μ |u| 1) (Edge.cost μ |u| 0)
  else {priorRadius μ ^ 2}

theorem Typical.zero_cost (h : H.Typical X ω) [IsFiniteMeasure μ]
    (hμ : μ ProductModel.unitInterval ≠ 0) :
    Tendsto (H.latentLoss X ω μ) atTop (𝓝 (zeroCost μ)) := by
  by_cases hf : inverseMass μ = ∞
  · rw [zeroCost, hf, ENNReal.toReal_top, div_zero]
    exact (h.prior_criteria hμ).2.mpr hf
  exact h.inverse_limit hμ hf

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace Follows
variable (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1)
include hx hb hu

/-- All cluster costs on growing histories, including both endpoints
of the allowed signal interval and the singular signal zero. -/
theorem ae_cost_limits :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ μ : Measure ℝ, IsFiniteMeasure μ →
      μ ProductModel.unitInterval ≠ 0 → ∀ c,
        MapClusterPt c atTop (H.latentLoss X ω μ) ↔ c ∈ limitingCosts μ u := by
  by_cases hn : u = 0
  · subst u
    filter_upwards [hx.ae_typical hb] with ω h ht μ hm hμ c
    rw [limitingCosts, ite_eq_left rfl, mem_singleton_iff]
    exact cluster_of_limit ((h ht).zero_cost hμ) c
  filter_upwards [hx.ae_normal_signal hb hu] with ω h ht μ hm hμ c
  rw [limitingCosts, ite_eq_right hn, (h ht).radius_limits hn hμ]
  split <;> rfl

theorem ae_cost_converges :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ ProductModel.unitInterval ≠ 0 →
      ((∃ c, Tendsto (H.latentLoss X ω μ) atTop (𝓝 c)) ↔
        ¬H.Growing X ω ∨ u = 0 ∨ priorRadius μ ≤ |u| ∨
          μ (edge |u| ∩ ProductModel.unitInterval) = 0) := by
  by_cases hn : u = 0
  · subst u
    filter_upwards [hx.ae_typical hb, hx.ae_finite] with ω hg hf μ hm hμ
    refine iff_of_true ?_ (Or.inr (Or.inl rfl))
    by_cases ht : H.Growing X ω
    · exact ⟨_, (hg ht).zero_cost hμ⟩
    obtain ⟨_, hh⟩ := hf ht
    exact ⟨_, hh.latent_limit hu hμ⟩
  filter_upwards [hx.ae_normal_signal hb hu, hx.ae_finite] with ω hg hf μ hm hμ
  by_cases ht : H.Growing X ω
  · simpa only [ht, not_true, false_or, hn] using (hg ht).radius_converges hn hμ
  obtain ⟨_, hh⟩ := hf ht
  exact iff_of_true ⟨_, hh.latent_limit hu hμ⟩ (Or.inl ht)

/-- A support-free test phrased just in terms of the restricted prior. -/
theorem ae_cost_unsettled :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ ProductModel.unitInterval ≠ 0 →
      ((¬∃ c, Tendsto (H.latentLoss X ω μ) atTop (𝓝 c)) ↔
        H.Growing X ω ∧ u ≠ 0 ∧ μ (outside |u| ∩ ProductModel.unitInterval) ≠ 0 ∧
          μ (edge |u| ∩ ProductModel.unitInterval) ≠ 0) := by
  filter_upwards [hx.ae_cost_converges hb hu] with ω h μ hm hμ
  rw [h μ hm hμ, not_or, not_or, not_or, not_not, not_le, lt_priorRadius hμ]

end Follows
end Rati.SLT.DiscountProbe.ProbePlan
