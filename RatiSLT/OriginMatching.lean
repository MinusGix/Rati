/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OriginDecisions
import Rati.Learning.NonnegativeCut

/-! # When can the direct and latent prices at the origin be interchanged?

The positive parts of their squared thresholds must coincide. Any
difference yields the full interval of disagreement frequencies,
even for the strict reversal in one specified direction.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {D L : ℝ → ℕ → Prop} {φ : ℕ → ℕ} {F G : ℝ → ℝ}
variable {r s : ℝ}

theorem HarmonicPath.origin_cutoffs (h : H.HarmonicPath X ω) (r : ℝ) :
    RealizesCutoff (fun i => H.scorePath 0 X i ω ^ 2) r
      (fun i => H.directPath X i ω) (H.originD X ω r) ∧
    RealizesCutoff (fun i => H.scorePath 0 X i ω ^ 2) r
      (fun i => H.latentPath X i ω) (H.originL X ω r) := by
  have hh (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in atTop, (H.scorePath 0 X i ω ^ 2 < r - ε →
        H.directPath X i ω < H.originD X ω r i ∧ H.latentPath X i ω < H.originL X ω r i) ∧
      (r + ε < H.scorePath 0 X i ω ^ 2 →
        H.originD X ω r i < H.directPath X i ω ∧ H.originL X ω r i < H.latentPath X i ω) := by
    filter_upwards [h.toTypical.origin_margin (sublinear_of_harmonic h.order) 1 1,
      h.approx.log_top.eventually (eventually_ge_atTop (r + 1)),
      h.approx.log_top.eventually (eventually_gt_atTop (1 / ε))] with i hi ht hu
    simp only [pow_one] at hi
    have hl := (div_lt_iff₀ he).mp hu
    have hp := (by positivity : 0 < 1 / ε).trans hu
    by_cases hz : H.originAligned X ω r i
    · rcases hz with ⟨hr, hh⟩ | ⟨hr, hh⟩
      · exact ⟨fun _ => hh, fun hi => False.elim (by linarith only [hr, hi, he])⟩
      exact ⟨fun hi => False.elim (by linarith only [hr, hi, he]), fun _ => hh⟩
    have hg := abs_lt.mp ((mul_lt_mul_iff_right₀ hp).mp ((hi r ht hz).trans hl))
    constructor <;> intro hh <;> exfalso <;> linarith only [hg.1, hg.2, hh]
  exact ⟨fun _ he => (hh _ he).mono fun _ hi =>
      ⟨fun h => (hi.1 h).1, fun h => (hi.2 h).1⟩,
    fun _ he => (hh _ he).mono fun _ hi =>
      ⟨fun h => (hi.1 h).2, fun h => (hi.2 h).2⟩⟩

def originReversal (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (r s : ℝ) (i : ℕ) :=
  H.conflict X ω i (H.originD X ω r i) (H.originL X ω s i)

namespace OriginPath
variable (h : H.OriginPath X ω)
include h

theorem latent_only (hrs : max 0 r < max 0 s) :
    AllFrequencies Occupation.count (fun i =>
      H.originD X ω r i < H.directPath X i ω ∧ H.latentPath X i ω < H.originL X ω s i) ∧
    ∀ᶠ i in atTop, H.directPath X i ω ≤ H.originD X ω r i →
      H.latentPath X i ω < H.originL X ω s i := by
  have hd := (h.toHarmonicPath.origin_cutoffs r).1
  have hl := (h.toHarmonicPath.origin_cutoffs s).2
  exact ⟨hd.nonnegative_counts hl hrs h.support.square_dwell h.toSupportedPath.clock
    (harmonic_gain h.order) (fun _ hp hq => ⟨hp, hq⟩) (fun _ _ hq he => hq.not_gt he.2),
    hd.ordered hl (lt_of_not_ge fun he => hrs.not_ge (max_le_max_left _ he))⟩

theorem direct_only (hsr : max 0 s < max 0 r) :
    AllFrequencies Occupation.count (fun i =>
      H.directPath X i ω < H.originD X ω r i ∧ H.originL X ω s i < H.latentPath X i ω) ∧
    ∀ᶠ i in atTop, H.latentPath X i ω ≤ H.originL X ω s i →
      H.directPath X i ω < H.originD X ω r i := by
  have hd := (h.toHarmonicPath.origin_cutoffs r).1
  have hl := (h.toHarmonicPath.origin_cutoffs s).2
  exact ⟨hl.nonnegative_counts hd hsr h.support.square_dwell h.toSupportedPath.clock
    (harmonic_gain h.order) (fun _ hp hq => ⟨hq, hp⟩) (fun _ _ hq he => hq.not_gt he.1),
    hl.ordered hd (lt_of_not_ge fun he => hsr.not_ge (max_le_max_left _ he))⟩

theorem mismatch (hne : max 0 r ≠ max 0 s) :
    AllFrequencies Occupation.count (H.originReversal X ω r s) := by
  have hd := (h.toHarmonicPath.origin_cutoffs r).1
  have hl := (h.toHarmonicPath.origin_cutoffs s).2
  have no (i) (hu : H.originD X ω r i < H.directPath X i ω)
      (hv : H.originL X ω s i < H.latentPath X i ω) :
      ¬H.originReversal X ω r s i :=
    fun hh => hh.elim (fun he => hu.not_ge he.1) (fun he => hv.not_ge he.1)
  rcases hne.lt_or_gt with hrs | hsr
  · exact hd.nonnegative_counts hl hrs h.support.square_dwell h.toSupportedPath.clock
      (harmonic_gain h.order) (fun _ hp hq => Or.inr ⟨hq.le, hp.le⟩) no
  exact hl.nonnegative_counts hd hsr h.support.square_dwell h.toSupportedPath.clock
    (harmonic_gain h.order) (fun _ hp hq => Or.inl ⟨hq.le, hp.le⟩)
    (fun i hv hu => no i hu hv)

theorem match_iff (r s : ℝ) :
    Tendsto (fraction Occupation.count (H.originReversal X ω r s)) atTop (𝓝 0) ↔
      max 0 r = max 0 s := by
  refine ⟨fun he => by_contra fun hn => (h.mismatch hn).not_tendsto 0 he, fun he => ?_⟩
  by_cases hrs : r = s
  · subst s
    exact h.toTangentPath.origin_match r
  have hh : r ≤ 0 ∧ s ≤ 0 := by
    simp only [max_def] at he
    split_ifs at he <;> constructor <;> order
  let E := fun _ : ℝ => H.originReversal X ω r s
  suffices UniformRare Occupation.count E from this.limit count_weights r
  have hu := h.toTangentPath.origin_safety
  apply ((hu.map (fun _ : ℝ => r)).union count_weights
    (hu.map (fun _ : ℝ => s))).eventually_mono count_weights
  filter_upwards with i _ hi
  exact hi.imp (fun hh' => ⟨hh.1, Or.inl hh'.1⟩) (fun hh' => ⟨hh.2, Or.inr hh'.1⟩)

end OriginPath
end Rati.SLT.DiscountProbe.ProbePlan
