/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TailBalance

/-! # Limits permitted by the sign proportions in prior tails

The lower and upper accumulation values constrain every subsequential
posterior law. These bounds use no assumptions on the speed or
regularity of decay of prior mass near the two endpoints.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {a b c x y u l r t ε : ℝ}
  {L : ℕ → ℝ → ℝ} {n : ℕ}
open SignRule
variable {φ : ℕ → ℕ} {p : ℝ}

namespace Tail

def lower (μ : Measure ℝ) := liminf (share μ) (𝓝[<] (priorRadius μ))

def upper (μ : Measure ℝ) := limsup (share μ) (𝓝[<] (priorRadius μ))

variable [IsFiniteMeasure μ] (hp : 0 < priorRadius μ)
include hp

theorem bounded : IsBoundedUnder (· ≤ ·) (𝓝[<] (priorRadius μ)) (share μ) ∧
    IsBoundedUnder (· ≥ ·) (𝓝[<] (priorRadius μ)) (share μ) := by
  have he : ∀ᶠ a in 𝓝[<] (priorRadius μ), share μ a ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT hp] with a ha using share_mem μ ha.1.le
  exact ⟨isBoundedUnder_of_eventually_le (he.mono fun _ ha => ha.2),
    isBoundedUnder_of_eventually_ge (he.mono fun _ ha => ha.1)⟩

theorem lower_cluster : MapClusterPt (lower μ) (𝓝[<] (priorRadius μ)) (share μ) :=
  MapClusterPt.liminf (bounded hp).1.isCoboundedUnder_ge (bounded hp).2

theorem upper_cluster : MapClusterPt (upper μ) (𝓝[<] (priorRadius μ)) (share μ) :=
  MapClusterPt.limsup (bounded hp).2.isCoboundedUnder_le (bounded hp).1

theorem range : 0 ≤ lower μ ∧ lower μ ≤ upper μ ∧ upper μ ≤ 1 := by
  refine ⟨le_liminf_of_le (bounded hp).1.isCoboundedUnder_ge ?_,
    liminf_le_limsup (bounded hp).1 (bounded hp).2,
    limsup_le_of_le (bounded hp).2.isCoboundedUnder_le ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hp] with a ha using (share_mem μ ha.1.le).1
  filter_upwards [Ioo_mem_nhdsLT hp] with a ha using (share_mem μ ha.1.le).2

theorem balanced_iff : Balanced μ p ↔ lower μ = p ∧ upper μ = p := by
  unfold Balanced
  exact ⟨fun h => ⟨h.liminf_eq, h.limsup_eq⟩, fun h =>
    tendsto_of_liminf_eq_limsup h.1 h.2 (bounded hp).1 (bounded hp).2⟩

theorem share_bounds (he : 0 < ε) :
    ∀ᶠ a in 𝓝[<] (priorRadius μ), share μ a ∈ Icc (lower μ - ε) (upper μ + ε) := by
  filter_upwards [eventually_lt_of_lt_liminf (sub_lt_self (lower μ) he) (bounded hp).2,
    eventually_lt_of_limsup_lt (lt_add_of_pos_right (upper μ) he) (bounded hp).1]
    with a hl hu using ⟨hl.le, hu.le⟩

end Tail

namespace AtRadius
open Tail
variable [IsFiniteMeasure μ] (h : AtRadius μ L)
include h

theorem sign_range (hc : MapClusterPt p atTop (fun n => probability μ (L n))) :
    p ∈ Icc (lower μ) (upper μ) := by
  have he (ε : ℝ) (he : 0 < ε) : p ∈ Icc (lower μ - ε) (upper μ + ε) :=
    h.cluster_between positiveReward.measurable.aestronglyMeasurable
      (ae_of_all _ positiveReward.unit) zero_le_one (share_bounds h.radius he) hc
  constructor
  · by_contra! hx
    linarith only [hx, (he _ (half_pos (sub_pos.mpr hx))).1]
  by_contra! hx
  linarith only [hx, (he _ (half_pos (sub_pos.mpr hx))).2]

theorem clusters (hg : Continuous g) (c : ℝ) :
    MapClusterPt c atTop (fun n => posteriorMean μ unitInterval g (slice (L n))) ↔
      ∃ p ∈ Icc (lower μ) (upper μ), MapClusterPt p atTop (fun n => probability μ (L n)) ∧
        mix p (g (priorRadius μ)) (g (-priorRadius μ)) = c := by
  constructor
  · intro hc
    obtain ⟨φ, hφ, ht⟩ := hc.tendsto_subseq
    obtain ⟨p, _, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
      (x := fun n => probability μ (L (φ n))) fun n =>
        probability_mem h.nonzero (h.cont _) (h.pos _)
    have hu := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hm : MapClusterPt p atTop (fun n => probability μ (L n)) :=
      MapClusterPt.of_comp hu he.mapClusterPt
    exact ⟨p, h.sign_range hm, hm, tendsto_nhds_unique
      (h.along hu he hg) (ht.comp hψ.tendsto_atTop)⟩
  rintro ⟨p, _, hp, rfl⟩
  obtain ⟨φ, hφ, ht⟩ := hp.tendsto_subseq
  exact MapClusterPt.of_comp hφ.tendsto_atTop (h.along hφ.tendsto_atTop ht hg).mapClusterPt

end AtRadius
end Rati.SLT.ProductModel
