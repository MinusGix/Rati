/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointPrices

/-! # Simultaneous limiting decisions under every clock

At the discontinuity of a price curve the share can depend on how
time is counted. Both extremal shares are attainable simultaneously
for every qualifying weighting, even without the slow variation
assumption on the prior.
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
open NormalRank
variable {v : ℝ}

private theorem one_side (hc : c ∈ Ioo a b) (hv : v = 0 ∨ v = 1) :
    ∃ s : Set ℝ, IsOpen s ∧ c ∈ closure s ∧ s ⊆ Icc a b ∧
      ∀ x ∈ s, (v = 0 → x < c) ∧ (v = 1 → c < x) := by
  rcases hv with rfl | rfl
  · refine ⟨Ioo a c, isOpen_Ioo, ?_, fun _ hx =>
      ⟨hx.1.le, hx.2.le.trans hc.2.le⟩, fun _ hx => ⟨fun _ => hx.2, by simp⟩⟩
    rw [closure_Ioo hc.1.ne]
    exact right_mem_Icc.mpr hc.1.le
  refine ⟨Ioo c b, isOpen_Ioo, ?_, fun _ hx =>
    ⟨hc.1.le.trans hx.1.le, hx.2.le⟩, fun _ hx => ⟨by simp, fun _ => hx.1⟩⟩
  rw [closure_Ioo hc.2.ne]
  exact left_mem_Icc.mpr hc.2.le

namespace EndpointPrior
variable (D : EndpointPrior μ longWindow) (h : H.SignalPath u X ω) (hu : |u| ≤ 1)
  [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0) (hr : priorRadius μ ≤ |u|)
include h hu hμ hr

theorem common_cutoff (hg : Continuous g)
    (hc : c ∈ Ioo (min (g (-priorRadius μ)) (g (priorRadius μ)))
      (max (g (-priorRadius μ)) (g (priorRadius μ)))) (hv : v = 0 ∨ v = 1) :
    let Y := H.latentReport X ω (D.rule.prior μ) g
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Y ∘ φ) atTop (𝓝 c) ∧
      ∀ w, H.DecisionWeights X ω w → ∀ p,
        Tendsto (fraction w (fun i => p < Y i) ∘ φ) atTop (𝓝 (cutoff c v p)) := by
  let Y := H.latentReport X ω (D.rule.prior μ) g
  obtain ⟨s, hs, hh, hsub, hside⟩ := one_side hc hv
  obtain ⟨A, ha⟩ := h.spans D.bands
  have hsel (x) (hx : x ∈ s) :
      ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, (A.select hφ).Near Y x := by
    have hm := (D.range_cluster h hu hr hμ hg x).mpr (hsub hx)
    obtain ⟨t, ht, rfl⟩ := (D.report_cluster h hu hr hμ hg x).mp hm
    obtain ⟨φ, hφ, he⟩ := (D.recurrent t ht).tendsto_subseq
    exact ⟨φ, hφ, (D.blocks_at h hu hμ hr ha hφ he).near _ hg⟩
  obtain ⟨φ, hφ, hn, he⟩ := Blocks.approach hs hh hsel
  refine ⟨_, (A.select hφ).strict, hn.current, fun w hw p => ?_⟩
  have hd := (ha.dominates hw).select hφ
  unfold cutoff
  rcases lt_trichotomy p c with hp | hp | hp
  · rw [ite_eq_left hp]
    exact hd.decision hn (P := fun x => p < x) (lt_mem_nhds hp)
  · subst p
    simp only [lt_self_iff_false, ite_false]
    rcases hv with rfl | rfl
    · exact hd.off (Eventually.of_forall fun j i hi =>
        ((hside _ (he j i (Ico_subset_Icc_self hi))).1 rfl).not_gt)
    exact hd.on (Eventually.of_forall fun j i hi =>
      (hside _ (he j i (Ico_subset_Icc_self hi))).2 rfl)
  rw [ite_eq_right hp.not_gt, ite_eq_left hp]
  exact hd.off ((hn.eventually (P := fun x => x < p) (gt_mem_nhds hp)).mono
    fun _ hj i hi => (hj i (Ico_subset_Icc_self hi)).not_gt)

end EndpointPrior
end Rati.SLT.DiscountProbe.ProbePlan
