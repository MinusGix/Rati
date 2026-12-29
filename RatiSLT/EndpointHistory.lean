/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TrackingMixtures

/-! # Joint limits of current and past reports

A single compact quantity, the probability assigned to the positive
endpoint, parametrizes the possible limits. On every subsequence a
further subsequence admits common blocks for every weight and payoff.
The mean absolute difference between an earlier report sampled by
any of these weights and the current report vanishes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation Rati.Learning.Tube
open MeasureTheory Filter Set Real
open scoped Topology

variable {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {u : ℝ}
  {w U V : ℕ → ℝ}
open ProductModel ProductModel.Edge SignRule
variable {μ : Measure ℝ} {g : ℝ → ℝ} {r a b c ε t : ℝ} {j n : ℕ}
  {A : Blocks}
variable {ν : Measure ℝ} {φ : ℕ → ℕ} {D : EndpointPrior μ longWindow}
variable {E : Type*} [TopologicalSpace E] {Z : ℕ → E} {z : E} {f : ℝ → ℝ}
namespace EndpointPrior
variable (D : EndpointPrior μ longWindow) (h : H.SignalPath u X ω) (hu : |u| ≤ 1)
  [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0) (hr : priorRadius μ ≤ |u|)
  (hd : D.Gradual)
include h hu hμ hr hd

theorem subtracks (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ A : Blocks, A.finish = φ ∘ ψ ∧
      H.TracksMixture X ω (D.rule.prior μ) (priorRadius μ) t A := by
  obtain ⟨t, ht, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
    (x := H.latentReport X ω μ D.rule.chance ∘ φ) fun _ => h.sign_bounds hu hr hμ D.rule _
  exact ⟨ψ, hψ, t, ht, D.tracks h hu hμ hr hd (hφ.comp hψ) he⟩

theorem statistic_clusters [T2Space E] [FirstCountableTopology E] {F : ℝ → E}
    (he : ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ A, H.TracksMixture X ω (D.rule.prior μ) (priorRadius μ) t A →
      Tendsto (Z ∘ A.finish) atTop (𝓝 (F t))) :
    MapClusterPt z atTop Z ↔ ∃ t ∈ Icc (0 : ℝ) 1, F t = z := by
  constructor
  · intro hz
    obtain ⟨φ, hφ, hφ'⟩ := hz.tendsto_subseq
    obtain ⟨ψ, hψ, t, ht, A, ha, hh⟩ := D.subtracks h hu hμ hr hd hφ
    have hl := he t ht A hh
    rw [ha] at hl
    exact ⟨t, ht, tendsto_nhds_unique hl (hφ'.comp hψ.tendsto_atTop)⟩
  rintro ⟨t, ht, rfl⟩
  obtain ⟨A, ha⟩ := D.blocks h hu hμ hr ht
  exact MapClusterPt.of_comp A.strict.tendsto_atTop (he t ht A ha).mapClusterPt

theorem statistic_limit (he : ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ A, H.TracksMixture X ω (D.rule.prior μ) (priorRadius μ) t A →
      Tendsto (Z ∘ A.finish) atTop (𝓝 z)) :
    Tendsto Z atTop (𝓝 z) := by
  by_contra hn
  obtain ⟨s, hs, ht⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop ht
  obtain ⟨ψ, _, t, ht, A, ha, hh'⟩ := D.subtracks h hu hμ hr hd hφ
  have hl := he t ht A hh'
  rw [ha] at hl
  obtain ⟨i, hi⟩ := (hl.eventually hs).exists
  exact hh (ψ i) hi


theorem deviation (hw : H.DecisionWeights X ω w) (hg : Continuous g) :
    let Y := H.latentReport X ω (D.rule.prior μ) g
    Tendsto (fun n => mean w (fun i => dist (Y i) (Y n)) n) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := latent_bounded ((D.rule.normalized μ).trans_ne hμ) H X ω hg
  refine D.statistic_limit h hu hμ hr hd fun t _ A ha =>
    (ha.dominates hw).deviation (ha.near _ hg)
      (C := M + |mix t (g (priorRadius μ)) (g (-priorRadius μ))|) fun n => ?_
  rw [Real.dist_eq]
  exact (abs_sub _ _).trans (add_le_add (abs_le.mpr (hM _)) le_rfl)

theorem joint_history (hw : H.DecisionWeights X ω w) (hg : Continuous g) (hf : Continuous f)
    (x : ℝ) (ρ : ProbabilityMeasure ℝ) :
    MapClusterPt (x, ρ) atTop (fun n => (H.latentReport X ω (D.rule.prior μ) g n,
      weightedLaw w (H.latentReport X ω (D.rule.prior μ) f) n)) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, mix t (g (priorRadius μ)) (g (-priorRadius μ)) = x ∧
        pointLaw (mix t (f (priorRadius μ)) (f (-priorRadius μ))) = ρ := by
  simp only [← Prod.mk.injEq]
  exact D.statistic_clusters h hu hμ hr hd (F := fun t =>
    (mix t (g (priorRadius μ)) (g (-priorRadius μ)),
      pointLaw (mix t (f (priorRadius μ)) (f (-priorRadius μ)))))
    fun _ _ _ ha => (ha.current hg).prodMk_nhds (ha.law hw hf)

theorem joint_averages (hw : H.DecisionWeights X ω w) (hw' : H.DecisionWeights X ω V)
    (hg : Continuous g) (hf : Continuous f) (x y : ℝ) :
    MapClusterPt (x, y) atTop (fun n => (mean w (H.latentReport X ω (D.rule.prior μ) g) n,
      mean V (H.latentReport X ω (D.rule.prior μ) f) n)) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, mix t (g (priorRadius μ)) (g (-priorRadius μ)) = x ∧
        mix t (f (priorRadius μ)) (f (-priorRadius μ)) = y := by
  have hm := (D.rule.normalized μ).trans_ne hμ
  simp only [← Prod.mk.injEq]
  exact D.statistic_clusters h hu hμ hr hd (F := fun t =>
    (mix t (g (priorRadius μ)) (g (-priorRadius μ)),
      mix t (f (priorRadius μ)) (f (-priorRadius μ))))
    fun _ _ _ ha => (ha.average hm hw hg).prodMk_nhds (ha.average hm hw' hf)

end EndpointPrior
end Rati.SLT.DiscountProbe.ProbePlan
