/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TangentPrice
import RatiSLT.OffsetSupport
import Rati.Learning.DecisionCutoff

/-! # Alignment at the square-root scale

The exceptional fraction is small uniformly over the two parameters.
The score cutoff stays above a positive constant. Its displacement in
raw score units stays in a bounded interval.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}

def directOffer (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a b : ℝ) (i : ℕ) :=
  tangentDirectPrice (H.timePath X i ω) a b

def latentOffer (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a b : ℝ) (i : ℕ) :=
  tangentLatentPrice (H.timePath X i ω) a b

def tangentConflict (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a b c : ℝ) (i : ℕ) :=
  H.conflict X ω i (H.directOffer X ω a b i) (H.latentOffer X ω a c i)

theorem tangentAligned.prices (h : H.tangentAligned X ω a b i) :
    (H.absoluteOffset X ω a i < b ∧ H.directPath X i ω < H.directOffer X ω a b i ∧
      H.latentPath X i ω < H.latentOffer X ω a b i) ∨
    (b < H.absoluteOffset X ω a i ∧ H.directOffer X ω a b i < H.directPath X i ω ∧
      H.latentOffer X ω a b i < H.latentPath X i ω) := by
  have ht := zero_lt_two.trans_le (H.time_ge X i ω)
  have hy := H.latentPath_mem X ω i
  simp only [directOffer, latentOffer, tangentDirectPrice, tangentLatentPrice,
    lt_div_iff₀' ht, div_lt_iff₀' ht, lt_capped hy, capped_lt hy]
  exact h

theorem tangentAligned.agree (h : H.tangentAligned X ω a b i) :
    ¬H.tangentConflict X ω a b b i := by
  intro hh
  rcases h.prices with ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩
  · exact hh.elim (fun he => hl.not_ge he.2) (fun he => hd.not_ge he.2)
  exact hh.elim (fun he => hd.not_ge he.1) (fun he => hl.not_ge he.1)

theorem Typical.at_threshold (h : H.Typical X ω) (ha : 0 < a) (b : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop,
      (H.absoluteOffset X ω a i < b - ε →
        H.directPath X i ω < H.directOffer X ω a b i ∧
        H.latentPath X i ω < H.latentOffer X ω a b i) ∧
      (b + ε < H.absoluteOffset X ω a i →
        H.directOffer X ω a b i < H.directPath X i ω ∧
        H.latentOffer X ω a b i < H.latentPath X i ω) := by
  have hh := (h.approx.log_top.atTop_mul_atTop₀ h.approx.log_top).atTop_mul_const he
  filter_upwards [h.tangent_margin ha |b|, hh.eventually (eventually_gt_atTop (1 / 2))]
    with i hi hu
  by_cases ht : H.tangentAligned X ω a b i
  · rcases ht.prices with ⟨hx, hd, hl⟩ | ⟨hx, hd, hl⟩
    · exact ⟨fun _ => ⟨hd, hl⟩, fun hg => False.elim (by linarith only [he, hx, hg])⟩
    exact ⟨fun hg => False.elim (by linarith only [he, hx, hg]), fun _ => ⟨hd, hl⟩⟩
  have hl : |H.absoluteOffset X ω a i - b| < ε := by
    by_contra! hc
    have hv := hi a le_rfl b le_rfl ht
    rw [offsetBand, ← absoluteOffset, sq] at hv
    exact hu.not_ge ((mul_le_mul_of_nonneg_left hc (mul_self_nonneg _)).trans hv)
  rw [abs_lt] at hl
  constructor <;> intro hh <;> exfalso <;> linarith only [hl.1, hl.2, hh]

theorem Typical.direct_cutoff (h : H.Typical X ω) (ha : 0 < a) (b : ℝ) :
    RealizesCutoff (H.absoluteOffset X ω a) b (fun i => H.directPath X i ω)
      (H.directOffer X ω a b) := fun _ he => (h.at_threshold ha b he).mono
    fun _ hi => ⟨fun hh => (hi.1 hh).1, fun hh => (hi.2 hh).1⟩

theorem Typical.latent_cutoff (h : H.Typical X ω) (ha : 0 < a) (b : ℝ) :
    RealizesCutoff (H.absoluteOffset X ω a) b (fun i => H.latentPath X i ω)
      (H.latentOffer X ω a b) := fun _ he => (h.at_threshold ha b he).mono
    fun _ hi => ⟨fun hh => (hi.1 hh).2, fun hh => (hi.2 hh).2⟩

structure TangentPath (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) : Prop
    extends H.HarmonicPath X ω where
  bands : ∀ B, UniformRare Occupation.count (fun p : ℝ × ℝ => fun i =>
    |p.2| ≤ B ∧ offsetBand |H.scorePath 0 X i ω| (H.timePath X i ω) p.1 p.2)

private theorem reflect_band {s t a b : ℝ} (h : s ≤ 0) (hh : offsetBand |s| t a b) :
    offsetBand s t (-a) (-b) := by
  rw [offsetBand, abs_of_nonpos h] at hh
  rwa [offsetBand, show s - -a * √t - -b = -(-s - a * √t - b) by ring, abs_neg]

theorem Follows.ae_tangent [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, HarmonicOrder (H.infoStep X ω) → H.TangentPath X ω := by
  filter_upwards [hx.ae_harmonic hb, hx.ae_local_grid hb] with ω hh hg hw
  refine ⟨hh hw, fun B => ?_⟩
  have h := hg hw
  have he := hw.ordinary h.clock (fun i => H.time_succ X i ω)
    (h.rare.offset h.clock (fun i => sq_nonneg _) B)
  apply (he.union count_weights (he.map (fun p : ℝ × ℝ => (-p.1, -p.2)))).eventually_mono
    count_weights
  filter_upwards with i p hi
  rcases le_total 0 (H.scorePath 0 X i ω) with hs | hs
  · left
    rwa [abs_of_nonneg hs] at hi
  exact Or.inr ⟨(abs_neg _).trans_le hi.1, reflect_band hs hi.2⟩

namespace TangentPath
variable (h : H.TangentPath X ω)
include h

theorem aligned (hδ : 0 < δ) (B : ℝ) :
    UniformRare Occupation.count (fun p : ℝ × ℝ => fun i =>
      δ ≤ p.1 ∧ |p.2| ≤ B ∧ ¬H.tangentAligned X ω p.1 p.2 i) := by
  apply (h.bands B).eventually_mono count_weights
  filter_upwards [h.toTypical.tangent_margin hδ B] with i hi p hp
  exact ⟨hp.2.1, hi _ hp.1 _ hp.2.1 hp.2.2⟩

theorem matched (hδ : 0 < δ) (B : ℝ) :
    UniformRare Occupation.count (fun p : ℝ × ℝ => fun i =>
      δ ≤ p.1 ∧ |p.2| ≤ B ∧ H.tangentConflict X ω p.1 p.2 p.2 i) := by
  apply (h.aligned hδ B).eventually_mono count_weights
  filter_upwards with i p hp
  exact ⟨hp.1, hp.2.1, fun hh => hh.agree hp.2.2⟩

theorem match_limit (ha : 0 < a) (b : ℝ) :
    Tendsto (fraction Occupation.count (H.tangentConflict X ω a b b)) atTop (𝓝 0) := by
  simpa only [le_refl, true_and] using (h.matched ha |b|).limit count_weights (a, b)

end TangentPath

end Rati.SLT.DiscountProbe.ProbePlan
