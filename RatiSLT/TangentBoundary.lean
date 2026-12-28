/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TangentAlignment
import RatiSLT.PricePowers

/-! # The matching rule and its converse

For each fixed positive cutoff the same paths work for every pair of
displacements. A mismatch causes one direction of strict disagreement
with every subsequential frequency. The opposite reversal disappears.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}

structure BoundaryPath (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) : Prop
    extends H.TangentPath X ω where
  pos : 0 < a
  support : LocalSupport (H.absoluteOffset X ω a) (fun i => H.timePath X i ω)

theorem Follows.ae_boundary_path [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H 0 X) (hb : H.Bounded) (ha : 0 < a) :
    ∀ᵐ ω ∂P, HarmonicOrder (H.infoStep X ω) → H.BoundaryPath X ω a := by
  filter_upwards [hx.ae_tangent hb, hx.ae_offset hb a] with ω hh he hw
  have ht := growing_of_harmonic hw
  have hs := he ht (small_of_harmonic hw)
  unfold offset at hs
  exact ⟨hh hw, ha, hs.abs_sub (H.time_mono X ω)
    ((tendsto_sqrt_atTop.comp ht).const_mul_atTop ha)⟩

namespace BoundaryPath
variable (h : H.BoundaryPath X ω a)
include h

theorem latent_only (hbc : b < c) :
    AllFrequencies Occupation.count (fun i =>
      H.directOffer X ω a b i < H.directPath X i ω ∧
        H.latentPath X i ω < H.latentOffer X ω a c i) ∧
    ∀ᶠ i in atTop, H.directPath X i ω ≤ H.directOffer X ω a b i →
      H.latentPath X i ω < H.latentOffer X ω a c i := by
  have hd := h.toTypical.direct_cutoff h.pos b
  have hl := h.toTypical.latent_cutoff h.pos c
  exact ⟨hd.counts hl hbc h.support h.toSupportedPath.clock (harmonic_gain h.order)
    (fun _ hp hq => ⟨hp, hq⟩) (fun _ hp _ he => hp.not_gt he.1), hd.ordered hl hbc⟩

theorem direct_only (hcb : c < b) :
    AllFrequencies Occupation.count (fun i =>
      H.directPath X i ω < H.directOffer X ω a b i ∧
        H.latentOffer X ω a c i < H.latentPath X i ω) ∧
    ∀ᶠ i in atTop, H.latentPath X i ω ≤ H.latentOffer X ω a c i →
      H.directPath X i ω < H.directOffer X ω a b i := by
  have hd := h.toTypical.direct_cutoff h.pos b
  have hl := h.toTypical.latent_cutoff h.pos c
  exact ⟨hl.counts hd hcb h.support h.toSupportedPath.clock (harmonic_gain h.order)
    (fun _ hp hq => ⟨hq, hp⟩) (fun _ hp _ he => hp.not_gt he.2), hl.ordered hd hcb⟩

theorem mismatch (hne : b ≠ c) :
    AllFrequencies Occupation.count (H.tangentConflict X ω a b c) := by
  have hd := h.toTypical.direct_cutoff h.pos b
  have hl := h.toTypical.latent_cutoff h.pos c
  have no (n) (hu : H.directPath X n ω < H.directOffer X ω a b n)
      (hv : H.latentPath X n ω < H.latentOffer X ω a c n) :
      ¬H.tangentConflict X ω a b c n :=
    fun hh => hh.elim (fun he => hv.not_ge he.2) (fun he => hu.not_ge he.2)
  rcases hne.lt_or_gt with hbc | hcb
  · exact hd.counts hl hbc h.support h.toSupportedPath.clock (harmonic_gain h.order)
      (fun _ hp hq => Or.inr ⟨hq.le, hp.le⟩) no
  exact hl.counts hd hcb h.support h.toSupportedPath.clock (harmonic_gain h.order)
    (fun _ hp hq => Or.inl ⟨hq.le, hp.le⟩) (fun n hv hu => no n hu hv)

theorem match_iff (b c : ℝ) :
    Tendsto (fraction Occupation.count (H.tangentConflict X ω a b c)) atTop (𝓝 0) ↔ b = c := by
  refine ⟨fun he => by_contra fun hn => (h.mismatch hn).not_tendsto 0 he, ?_⟩
  rintro rfl
  exact h.toTangentPath.match_limit h.pos b

variable {V : ℕ → ℝ}

/-- A lower bound on the offer suffices, even with arbitrary dependence on the record. -/
theorem higher (hbc : b < c) (hv : ∀ᶠ i in atTop, H.latentOffer X ω a c i ≤ V i) :
    AllFrequencies Occupation.count (fun i =>
      H.conflict X ω i (H.directOffer X ω a b i) (V i)) := by
  have hd := h.toTypical.direct_cutoff h.pos b
  have hl := h.toTypical.latent_cutoff h.pos c
  refine Dwell.all ((hd.between hl hbc h.support).mono ?_) ((hd.below hl h.support).mono ?_)
    h.toSupportedPath.clock (harmonic_gain h.order)
  · filter_upwards [hv] with i hi hh using Or.inr ⟨hh.2.le.trans hi, hh.1.le⟩
  filter_upwards [hv] with i hi hh he
  exact he.elim (fun h => (hh.2.trans_le hi).not_ge h.2) (fun h => hh.1.not_ge h.2)

theorem lower (hcb : c < b) (hv : ∀ᶠ i in atTop, V i ≤ H.latentOffer X ω a c i) :
    AllFrequencies Occupation.count (fun i =>
      H.conflict X ω i (H.directOffer X ω a b i) (V i)) := by
  have hd := h.toTypical.direct_cutoff h.pos b
  have hl := h.toTypical.latent_cutoff h.pos c
  refine Dwell.all ((hl.between hd hcb h.support).mono ?_) ((hd.above hl h.support).mono ?_)
    h.toSupportedPath.clock (harmonic_gain h.order)
  · filter_upwards [hv] with i hi hh using Or.inl ⟨hh.2.le, hi.trans hh.1.le⟩
  filter_upwards [hv] with i hi hh he
  exact he.elim (fun h => hh.1.not_ge h.1) (fun h => (hi.trans_lt hh.2).not_ge h.1)

end BoundaryPath
end Rati.SLT.DiscountProbe.ProbePlan
