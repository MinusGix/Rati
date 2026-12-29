/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointLimits
import RatiSLT.SignDistance

/-! # Arbitrarily close priors with maximal signed oscillation

The new prior agrees with the original one below the first band.
All magnitudes and all original support points are preserved. The
construction works at once for every bounded probing plan and every
signal at or beyond the prior radius.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Filter Set ProductModel ProductModel.Edge SignRule
open scoped ENNReal Topology

variable {μ : Measure ℝ} {u r a b c ε t : ℝ} {g : ℝ → ℝ}
  {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {W : ℕ → ℝ → ℝ}

structure EndpointPrior (μ : Measure ℝ) (W : ℕ → ℝ → ℝ) where
  bands : ConcentrationBands μ W
  rule : SignRule
  target : ℕ → ℝ
  unit : ∀ j, target j ∈ Icc (0 : ℝ) 1
  recurrent : ∀ t ∈ Icc (0 : ℝ) 1, MapClusterPt t atTop target
  assigns : bands.assigns rule target
  unchanged : rule.Unchanged (bands.radius 0)
  retains : rule.Retains

namespace EndpointPrior

/-- Consecutive target probabilities differ by a quantity tending to zero. -/
def Gradual (D : EndpointPrior μ W) :=
  Tendsto (fun j => D.target (j + 1) - D.target j) atTop (𝓝 0)

theorem construct_gradual [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
    (h₀ : μ (ProductModel.unitInterval ∩ edge (priorRadius μ)) = 0)
    (ha : a < priorRadius μ) (W : ℕ → ℝ → ℝ) :
    ∃ D : EndpointPrior μ W, D.bands.radius 0 = a ∧ D.Gradual := by
  obtain ⟨p, hp, ht, hv⟩ := Rati.Learning.Occupation.slow_targets
  obtain ⟨B, hB⟩ := ConcentrationBands.exists_bands hμ h₀ ha W
  have hu : ∀ j, p j ∈ Icc (0 : ℝ) 1 := fun j => Ioo_subset_Icc_self (hp j)
  obtain ⟨P, hf, hk⟩ := B.assign hu
  have hs : P.Unchanged (B.radius 0) := by
    intro x hx
    apply hk
    intro he
    obtain ⟨j, hj⟩ := mem_iUnion.mp he
    exact hj.1.not_ge (hx.trans (B.increasing.monotone (Nat.zero_le j)))
  have hr : P.Retains := by
    intro x
    by_cases hx : x ∈ ⋃ j, B.band j
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      rw [hf j x hj]
      exact ⟨fun _ => (hp j).1, fun _ => (hp j).2⟩
    rw [hk x hx]
    constructor
    · intro h
      simp [h]
    intro h
    simp [h.not_ge]
  exact ⟨⟨B, P, p, hu, ht, hf, hs, hr⟩, hB, hv⟩

theorem construct [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
    (h₀ : μ (ProductModel.unitInterval ∩ edge (priorRadius μ)) = 0)
    (ha : a < priorRadius μ) (W : ℕ → ℝ → ℝ) :
    ∃ D : EndpointPrior μ W, D.bands.radius 0 = a := by
  obtain ⟨D, ha, _⟩ := construct_gradual hμ h₀ ha W
  exact ⟨D, ha⟩

theorem near_gradual [IsProbabilityMeasure μ] (hμ : μ ProductModel.unitInterval = 1)
    (h₀ : μ (ProductModel.unitInterval ∩ edge (priorRadius μ)) = 0)
    (he : 0 < ε) (W : ℕ → ℝ → ℝ) :
    ∃ D : EndpointPrior μ W, D.Gradual ∧ ∀ s : Set ℝ, MeasurableSet s →
      |(D.rule.prior μ).real s - μ.real s| < ε := by
  have hm := hμ.trans_ne one_ne_zero
  have ht := ControlledRecord.small_tail hm h₀
  have hmem : ∀ᵐ x ∂μ, x ∈ ProductModel.unitInterval :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).mpr hμ
  rw [Measure.restrict_eq_self_of_ae_mem hmem] at ht
  obtain ⟨a, ha, hh⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (gt_mem_nhds he))).exists
  obtain ⟨D, hd, hg⟩ := construct_gradual hm h₀ (a := a) ha W
  rw [← hd] at hh
  exact ⟨D, hg, fun _ hs => (D.unchanged.distance μ hs).trans_lt hh⟩

theorem near [IsProbabilityMeasure μ] (hμ : μ ProductModel.unitInterval = 1)
    (h₀ : μ (ProductModel.unitInterval ∩ edge (priorRadius μ)) = 0)
    (he : 0 < ε) (W : ℕ → ℝ → ℝ) :
    ∃ D : EndpointPrior μ W, ∀ s : Set ℝ, MeasurableSet s →
      |(D.rule.prior μ).real s - μ.real s| < ε := by
  obtain ⟨D, _, hd⟩ := near_gradual hμ h₀ he W
  exact ⟨D, hd⟩

variable (D : EndpointPrior μ W)

theorem support (μ : Measure ℝ) (D : EndpointPrior μ W) :
    μ.support ⊆ (D.rule.prior μ).support :=
  (D.retains.absolutelyContinuous μ).support_mono

theorem full_support [IsProbabilityMeasure μ] (hμ : μ ProductModel.unitInterval = 1)
    (hs : μ.support = ProductModel.unitInterval) :
    (D.rule.prior μ).support = μ.support := by
  refine Set.Subset.antisymm ?_ (D.support μ)
  rw [hs]
  exact Measure.support_subset_of_isClosed isClosed_Icc
    ((mem_ae_iff_prob_eq_one measurableSet_Icc).mpr ((D.rule.normalized μ).trans hμ))

variable [IsFiniteMeasure μ] (h : H.SignalPath u X ω) (hu : |u| ≤ 1)
  (hr : priorRadius μ ≤ |u|) (hμ : μ ProductModel.unitInterval ≠ 0)
include h hu hr hμ

theorem chance_cluster (ht : t ∈ Icc (0 : ℝ) 1) :
    MapClusterPt t atTop (H.latentReport X ω μ D.rule.chance) :=
  h.window_clusters hu hr hμ D.unit D.assigns (D.recurrent t ht)

theorem mixtures : H.AllEndpointMixtures X ω (D.rule.prior μ) (priorRadius μ) :=
  h.all_mixtures hu hr hμ fun _ => D.chance_cluster h hu hr hμ

theorem report_cluster (hg : Continuous g) (c : ℝ) :
    MapClusterPt c atTop (H.latentReport X ω (D.rule.prior μ) g) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, mix t (g (priorRadius μ)) (g (-priorRadius μ)) = c := by
  rw [h.sign_clusters hu hr hμ D.rule _ hg]
  exact exists_congr fun t => and_congr_right fun ht =>
    and_iff_right (D.chance_cluster h hu hr hμ ht)

end EndpointPrior
end Rati.SLT.DiscountProbe.ProbePlan
