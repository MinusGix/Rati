/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointBlocks
import Rati.Learning.OverlappingBlocks

/-! # Tracking through the transitions between windows

If the targets vary slowly from band to band, the two adjacent
bands suffice to control the intervening times. Every subsequence
with converging signed estimates admits common blocks for the full
family of payoffs and clocks.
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

theorem Spans.start_top {B : ConcentrationBands μ longWindow} (hs : H.Spans X ω B A) :
    Tendsto A.start atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  filter_upwards [B.start_top.eventually (eventually_gt_atTop (H.timePath X N ω))]
    with j hj
  have hl := (hs.during j _ (left_mem_Icc.mpr (A.ordered j))).1
  exact le_of_not_gt fun h => hj.not_ge (hl.trans (H.time_mono X ω h.le))

namespace EndpointPrior
variable (D : EndpointPrior μ longWindow) (h : H.SignalPath u X ω) (hu : |u| ≤ 1)
  [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0) (hr : priorRadius μ ≤ |u|)
  (hd : D.Gradual)
include h hu hμ hr hd

theorem overlap (hs : H.Spans X ω D.bands A) :
    A.Overlap (H.latentReport X ω μ D.rule.chance) D.target := by
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.controlled hu hr)
  have hh := (tendsto_zero_iff_abs_tendsto_zero _).mp hd
  have ht := hh.add ((bandError_zero.div_const 2).add
    ((bandError_zero.comp (tendsto_add_atTop_nat 1)).div_const 2))
  simp only [zero_div, zero_add] at ht
  filter_upwards [hs.start_top.eventually (eventually_ge_atTop N),
    ht.eventually (gt_mem_nhds he)] with j hj hk n hn
  obtain ⟨z, hc, hz⟩ := hN n (hj.trans hn.1)
  have hl := hs.during j _ (left_mem_Icc.mpr (A.ordered j))
  have hu' := hs.during (j + 1) _ (right_mem_Icc.mpr (A.ordered (j + 1)))
  rw [Real.dist_eq, latentReport, ← hz]
  exact (ConcentrationBands.adjacent_error hμ D.unit D.assigns (j := j) (z := z)
    (by rw [hc]; exact hl.1.trans (H.time_mono X ω hn.1))
    (by rw [hc]; exact (H.time_mono X ω hn.2).trans hu'.2)).trans hk

theorem tracks (hφ : StrictMono φ)
    (ht : Tendsto (H.latentReport X ω μ D.rule.chance ∘ φ) atTop (𝓝 t)) :
    ∃ A : Blocks, A.finish = φ ∧
      H.TracksMixture X ω (D.rule.prior μ) (priorRadius μ) t A := by
  obtain ⟨A, hs⟩ := h.spans D.bands
  refine ⟨A.along hφ, rfl, fun hw => (hs.dominates hw).along hφ, fun g hg => ?_⟩
  let f p := mix p (g (priorRadius μ)) (g (-priorRadius μ))
  have hc : Continuous f := by unfold f mix; fun_prop
  have hh := ((D.overlap h hu hμ hr hd hs).near hφ ht).map (hc.continuousAt (x := t))
  refine hh.transfer (Blocks.along_top hs.start_top hφ) ?_
  simp only [Real.dist_eq]
  exact (tendsto_zero_iff_abs_tendsto_zero _).mp (D.rule.mixture (h.radial hu) hμ hr hg)


/-- A report with distinct endpoint values determines the common
mixing probability and hence the entire limiting family. -/
theorem tracks_report (hg : Continuous g) (hne : g (priorRadius μ) ≠ g (-priorRadius μ))
    (hφ : StrictMono φ)
    (hc : Tendsto (H.latentReport X ω (D.rule.prior μ) g ∘ φ) atTop (𝓝 c)) :
    ∃ A : Blocks, A.finish = φ ∧ H.TracksMixture X ω (D.rule.prior μ) (priorRadius μ)
      ((c - g (-priorRadius μ)) / (g (priorRadius μ) - g (-priorRadius μ))) A := by
  apply D.tracks h hu hμ hr hd hφ
  let a := g (priorRadius μ)
  let b := g (-priorRadius μ)
  have he := hc.sub ((D.rule.mixture (h.radial hu) hμ hr hg).comp hφ.tendsto_atTop)
  rw [sub_zero] at he
  refine (((he.sub_const b).div_const (a - b))).congr fun i => ?_
  let q := H.latentReport X ω μ D.rule.chance (φ i)
  let x := H.latentReport X ω (D.rule.prior μ) g (φ i)
  change (x - (x - mix q a b) - b) / (a - b) = q
  exact (div_eq_iff (sub_ne_zero.mpr hne)).mpr (by unfold mix a b; ring)

theorem tracks_signed (hp : 0 < priorRadius μ) (hφ : StrictMono φ)
    (hc : Tendsto (H.latentReport X ω (D.rule.prior μ) id ∘ φ) atTop (𝓝 c)) :
    ∃ A : Blocks, A.finish = φ ∧ H.TracksMixture X ω (D.rule.prior μ) (priorRadius μ)
      ((c + priorRadius μ) / (2 * priorRadius μ)) A := by
  simpa only [id_eq, sub_neg_eq_add, two_mul] using
    D.tracks_report h hu hμ hr hd continuous_id (ne_of_gt (neg_lt_self hp)) hφ hc

end EndpointPrior
end Rati.SLT.DiscountProbe.ProbePlan
