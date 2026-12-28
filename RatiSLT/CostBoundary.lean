/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeBoundary
import RatiSLT.PeakSeries

/-! # The upper class shared by two posterior costs

The direct level and the exponential of the latent correction
track one another to bounded absolute error on the entire tail,
including all returns to the central region.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {c z t b : ℝ}
open LogEpoch
variable {d x : ℝ} {Z : ℕ → ℝ}
open NormalBand Local Real
variable {B : ℝ → ℝ}

namespace Typical

variable (h : H.Typical X ω)
include h

/-- For each tolerance there is a fixed cutoff and a finite time
beyond which every direct level above that cutoff has the stated gap. -/
theorem gap_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ᶠ n in atTop, K ≤ H.directLevel X ω n →
      |H.directLevel X ω n - exp (H.latentLevel X ω n) - 2| < δ := by
  by_contra he
  have hh (k : ℕ) : ∃ n ≥ k, (k : ℝ) ≤ H.directLevel X ω n ∧
      δ ≤ |H.directLevel X ω n - exp (H.latentLevel X ω n) - 2| := by
    by_contra hu
    apply he
    refine ⟨k, ?_⟩
    filter_upwards [eventually_ge_atTop k] with n hn hb
    exact lt_of_not_ge fun hl => hu ⟨n, hn, hb, hl⟩
  choose φ hp using hh
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono (fun k => (hp k).1) tendsto_id
  have hg := h.peak_gap ht
    (tendsto_atTop_mono (fun k => (hp k).2.1) tendsto_natCast_atTop_atTop)
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hg δ hδ).exists
  rw [Real.dist_eq] at hk
  exact (hp k).2.2.not_gt hk

theorem direct_distance :
    ∀ᶠ n in atTop, H.standardized X n ω ^ 2 < H.directLevel X ω n ∧
      H.directLevel X ω n < H.standardized X n ω ^ 2 + 2 := by
  filter_upwards [Metric.tendsto_nhds.mp h.direct_approx 1 zero_lt_one] with n hn
  rw [Real.dist_eq, sub_zero, abs_lt] at hn
  constructor <;> linarith only [hn.1, hn.2]

theorem bounded_gap :
    ∃ C : ℝ, ∀ᶠ n in atTop, |exp (H.latentLevel X ω n) - H.directLevel X ω n| ≤ C := by
  obtain ⟨K, hk⟩ := h.gap_cutoff zero_lt_one
  let M := exp (logShift (√K) + 1)
  refine ⟨max 3 (max K M), ?_⟩
  filter_upwards [hk, h.direct_distance,
    h.latent_approx.eventually (gt_mem_nhds zero_lt_one)] with n hg hd hl
  rcases le_or_gt K (H.directLevel X ω n) with hn | hn
  · have hh := abs_lt.mp (hg hn)
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (le_max_left (3 : ℝ) _) <;>
      linarith only [hh.1, hh.2]
  have hz := hd.1.trans hn
  have he : logShift (H.standardized X n ω) < logShift (√K) := by
    rw [logShift_report.lt, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.lt_sqrt (abs_nonneg _), sq_abs]
    exact hz
  have hm : exp (H.latentLevel X ω n) < M := Real.exp_lt_exp.mpr (by linarith only [hl, he])
  have hp := (sq_nonneg _).trans hd.1.le
  refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (le_max_right (3 : ℝ) (max K M))
  · linarith only [hn, exp_pos (H.latentLevel X ω n), le_max_left K M]
  linarith only [hm, hp, le_max_right K M]

end Typical

/-- Both learners on a single realization and for a fixed boundary. -/
structure CostLaw (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (B : ℝ → ℝ) : Prop
    extends H.Typical X ω where
  boundary : Boundary B
  direct : CrossingLaw B (fun n => H.timePath X n ω) (H.directLevel X ω)

namespace CostLaw

variable (h : H.CostLaw X ω B)
include h

theorem latent : CrossingLaw B (fun n => H.timePath X n ω)
    (fun n => exp (H.latentLevel X ω n)) := by
  obtain ⟨_, he⟩ := h.toTypical.bounded_gap
  exact h.direct.transfer he

theorem upper (hs : UpperClass B) (c : ℝ) :
    ∀ᶠ n in atTop, H.directLevel X ω n < B (H.timePath X n ω) + c ∧
      exp (H.latentLevel X ω n) < B (H.timePath X n ω) + c :=
  (h.direct.upper hs c).and (h.latent.upper hs c)

theorem high (hs : ¬UpperClass B) (c : ℝ) :
    ∃ᶠ n in atTop, B (H.timePath X n ω) + c < H.directLevel X ω n ∧
      B (H.timePath X n ω) + c < exp (H.latentLevel X ω n) := by
  obtain ⟨K, he⟩ := h.toTypical.bounded_gap
  refine ((h.direct.lower hs (c + |K|)).and_eventually he).mono fun n hn => ?_
  exact ⟨by linarith only [hn.1, abs_nonneg K],
    by linarith only [hn.1, (abs_le.mp hn.2).1, le_abs_self K]⟩

theorem low (c : ℝ) :
    ∃ᶠ n in atTop, H.directLevel X ω n < B (H.timePath X n ω) + c ∧
      exp (H.latentLevel X ω n) < B (H.timePath X n ω) + c := by
  obtain ⟨K, he⟩ := h.toTypical.bounded_gap
  have ht := h.boundary.grow.comp h.lil.grow
  refine ((h.toTypical.direct_lower.frequent 2 one_lt_two).and_eventually
    (he.and (ht.eventually (eventually_gt_atTop (2 + |K| - c))))).mono fun n hn => ?_
  have hh : 2 + |K| - c < B (H.timePath X n ω) := hn.2.2
  exact ⟨by linarith only [hn.1, hh, abs_nonneg K],
    by linarith only [hn.1, hh, (abs_le.mp hn.2.1).2, le_abs_self K]⟩

end CostLaw

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_cost_law (hx : Follows P H 0 X) (hb : H.Bounded) (h : Boundary B) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.CostLaw X ω B := by
  filter_upwards [hx.ae_typical hb, hx.ae_score_law hb h] with ω hh hs ht
  refine ⟨hh ht, h, (hs ht).transfer (c := 2) ?_⟩
  filter_upwards [(hh ht).direct_distance] with n hn
  rw [abs_of_pos (sub_pos.mpr hn.1)]
  linarith only [hn.2]

end Rati.SLT.DiscountProbe.ProbePlan
