/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorCurves
import RatiSLT.SignalCounts
import Rati.Learning.ReportLaws

/-! # Joint empirical distributions of posterior reports

One coordinate drives truth ranks and every reward report. At a
negative true signal the radial rank runs in the opposite direction.
The rank subsequence can be chosen before any observer's prior or
payoff is specified.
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

def radialIndex (u t : ℝ) := if u < 0 then 1 - t else t

theorem radialIndex_maps (u : ℝ) : MapsTo (radialIndex u) (Icc 0 1) (Icc 0 1) := by
  intro t ht
  unfold radialIndex
  split
  · exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  exact ht

namespace NormalSignal
variable (h : H.NormalSignal u X ω) (hu : |u| < 1) (hn : u ≠ 0)
include h hu hn

theorem radial_reference :
    Response (H.fisherStep u X ω) (H.referenceRank u X ω) (H.radialMass u X ω)
      (radialIndex u) := by
  refine ⟨h.weights, of_reverse h.weights h.moments (by simp [referenceRank]),
    fun _ => Ioo_subset_Icc_self (NormalRank.mem _), ?_, ?_⟩
  · unfold radialIndex
    by_cases h' : u < 0 <;> simp only [h', ↓reduceIte] <;> fun_prop
  have he (i : ℕ) : radialIndex u (H.referenceRank u X ω i) =
      NormalRank.rank (-H.orientedScore u X ω i) := by
    by_cases hs : u < 0
    · simp only [radialIndex, orientedScore, referenceRank, ite_eq_left hs, neg_neg,
        NormalRank.neg, sub_sub_cancel]
    simp only [radialIndex, orientedScore, referenceRank, ite_eq_right hs]
  simp only [he, Real.dist_eq]
  simpa only [abs_zero] using (h.oriented_rank hu hn).abs

theorem reward_reference [IsFiniteMeasure μ] (ho : 0 < outerMass μ |u|)
    (hg : AEStronglyMeasurable g (μ.restrict ProductModel.unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict ProductModel.unitInterval, |g x| ≤ 1) :
    Response (H.fisherStep u X ω) (H.referenceRank u X ω)
      (H.latentReport X ω μ g) (Edge.report μ |u| g ∘ radialIndex u) :=
  (h.reward_response hu hn ho hg hb).reindex (h.radial_reference hu hn) (radialIndex_maps u)

theorem truth_cost_response (hf : LocalPrior f u) [IsFiniteMeasure μ]
    (ho : 0 < outerMass μ |u|) :
    Response (H.fisherStep u X ω) (H.referenceRank u X ω)
      (fun i => (H.credibility X ω f (Iic u) i, H.latentLoss X ω μ i))
      (fun t => (t, Edge.cost μ |u| (radialIndex u t))) :=
  (h.truth_response hu hf).joint ((h.cost_response hu hn ho).reindex
    (h.radial_reference hu hn) (radialIndex_maps u))

end NormalSignal

namespace StableSignal
variable (h : H.StableSignal u X ω) (hu : |u| < 1) (hn : u ≠ 0)
  (hz : PrefixSupport (H.fisherScore u X ω))
include h hz

theorem reference_laws : AllLaws (H.referenceRank u X ω) :=
  all_laws hz h.reference_stable h.clock (fun _ => Ioo_subset_Icc_self (NormalRank.mem _))
    (by simp [referenceRank])

include hu hn

theorem radial_laws : AllLaws (H.radialMass u X ω) :=
  all_laws (oriented_profile hz) (h.radial_stable hu hn) h.clock
    (Fisher.share_mem _ _ hu.le) (h.oriented_rank hu hn)

/-- The choice of subsequence comes before all observers and payoffs.
There is no countability restriction on these choices. -/
theorem common_laws (hp : p ∈ Icc (0 : ℝ) 1) (hρ : UnitLaw ρ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ f, LocalPrior f u →
        Tendsto (H.credibility X ω f (Iic u) ∘ φ) atTop (𝓝 p) ∧
        Tendsto (countLaw (H.credibility X ω f (Iic u)) ∘ φ) atTop (𝓝 ρ)) ∧
      (∀ μ : Measure ℝ, IsFiniteMeasure μ → 0 < outerMass μ |u| →
        ∀ g : ℝ → ℝ, AEStronglyMeasurable g (μ.restrict ProductModel.unitInterval) →
          (∀ᵐ x ∂μ.restrict ProductModel.unitInterval, |g x| ≤ 1) →
          Tendsto (H.latentReport X ω μ g ∘ φ) atTop (𝓝 (Edge.report μ |u| g (radialIndex u p))) ∧
          Tendsto (countLaw (H.latentReport X ω μ g) ∘ φ) atTop
            (𝓝 (ρ.map (Edge.report μ |u| g ∘ radialIndex u)))) := by
  obtain ⟨φ, hφ, ht, hl⟩ := h.reference_laws hz p hp ρ hρ
  have hv := hφ.tendsto_atTop
  refine ⟨φ, hφ, fun f hf => ?_, fun μ hm ho g hg hb => ?_⟩
  · have hh := h.truth_response hu hf
    have he : ρ.map id = ρ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
    exact ⟨hh.along hv hp ht, he ▸ hh.map_law hv hρ hl⟩
  have hh := h.reward_reference hu hn ho hg hb
  exact ⟨hh.along hv hp ht, hh.map_law hv hρ hl⟩

end StableSignal
end Rati.SLT.DiscountProbe.ProbePlan
