/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionBlocks

/-! # Every endpoint mixture can dominate the history

For any mixing weight, the same sequence of blocks works for
every continuous payoff and every qualifying observation weight.
In particular the empirical laws of the reports can converge to
point masses at the same time as the current reports converge.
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

structure TracksMixture (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (ν : Measure ℝ) (r t : ℝ) (A : Blocks) : Prop where
  dominates : ∀ {w}, H.DecisionWeights X ω w → A.Dominates w
  near : ∀ g : ℝ → ℝ, Continuous g →
    A.Near (H.latentReport X ω ν g) (mix t (g r) (g (-r)))

namespace EndpointPrior
variable (D : EndpointPrior μ longWindow) (h : H.SignalPath u X ω) (hu : |u| ≤ 1)
  [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0) (hr : priorRadius μ ≤ |u|)
include h hu hμ hr

theorem blocks_at (hs : H.Spans X ω D.bands A) (hφ : StrictMono φ)
    (ht : Tendsto (D.target ∘ φ) atTop (𝓝 t)) :
    H.TracksMixture X ω (D.rule.prior μ) (priorRadius μ) t (A.select hφ) := by
  refine ⟨fun hw => (hs.dominates hw).select hφ, fun g hg ε he => ?_⟩
  let f p := mix p (g (priorRadius μ)) (g (-priorRadius μ))
  have hc : Continuous f := by unfold f mix; fun_prop
  have hp := Metric.tendsto_nhds.mp ((hc.tendsto t).comp ht) _ (half_pos he)
  have hh := h.window_report hu hr hμ D.unit D.assigns hg (half_pos he)
  filter_upwards [hφ.tendsto_atTop.eventually hh, hp] with j hj hk n hn
  have hu' := hj n (hs.during (φ j) n hn)
  rw [← Real.dist_eq] at hu'
  exact (dist_triangle _ (f (D.target (φ j))) _).trans_lt
    ((add_lt_add hu' hk).trans_eq (add_halves ε))

theorem blocks (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ A, H.TracksMixture X ω (D.rule.prior μ) (priorRadius μ) t A := by
  obtain ⟨A, ha⟩ := h.spans D.bands
  obtain ⟨φ, hφ, he⟩ := (D.recurrent t ht).tendsto_subseq
  exact ⟨_, D.blocks_at h hu hμ hr ha hφ he⟩

end EndpointPrior

namespace TracksMixture
variable (h : H.TracksMixture X ω ν r t A)
include h

theorem current (hg : Continuous g) :
    Tendsto (H.latentReport X ω ν g ∘ A.finish) atTop (𝓝 (mix t (g r) (g (-r)))) :=
  (h.near _ hg).current

theorem decision (hw : H.DecisionWeights X ω w) (hg : Continuous g) {Q : ℝ → Prop}
    (hq : ∀ᶠ x in 𝓝 (mix t (g r) (g (-r))), Q x) :
    Tendsto (fraction w (fun i => Q (H.latentReport X ω ν g i)) ∘ A.finish) atTop (𝓝 1) :=
  (h.dominates hw).decision (h.near _ hg) hq

theorem law (hw : H.DecisionWeights X ω w) (hg : Continuous g) :
    Tendsto (weightedLaw w (H.latentReport X ω ν g) ∘ A.finish)
      atTop (𝓝 (pointLaw (mix t (g r) (g (-r))))) :=
  (h.dominates hw).law (h.near _ hg)

theorem joint_law (hw : H.DecisionWeights X ω w) {f : ℝ → ℝ}
    (hg : Continuous g) (hf : Continuous f) :
    Tendsto (weightedLaw w (fun i =>
        (H.latentReport X ω ν g i, H.latentReport X ω ν f i)) ∘ A.finish)
      atTop (𝓝 (pointLaw (mix t (g r) (g (-r)), mix t (f r) (f (-r))))) :=
  (h.dominates hw).law ((h.near _ hg).prod (h.near _ hf))

theorem average [IsFiniteMeasure ν] (hν : ν ProductModel.unitInterval ≠ 0)
    (hw : H.DecisionWeights X ω w) (hg : Continuous g) :
    Tendsto (mean w (H.latentReport X ω ν g) ∘ A.finish) atTop (𝓝 (mix t (g r) (g (-r)))) := by
  obtain ⟨M, hM⟩ := latent_bounded hν H X ω hg
  refine (h.dominates hw).average (h.near _ hg) (C := M + |mix t (g r) (g (-r))|) fun n => ?_
  rw [Real.dist_eq]
  exact (abs_sub _ _).trans (add_le_add (abs_le.mpr (hM _)) le_rfl)

end TracksMixture
end Rati.SLT.DiscountProbe.ProbePlan
