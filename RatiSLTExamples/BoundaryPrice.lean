/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CostBoundary
import RatiSLTExamples.PeakPrice

/-! # A common switching test for prices on a growing boundary

Price safety at B(t)/t for the direct learner and at
1/log t + log B(t)/(log t)² for the latent learner.
Both strict recommendations can be compared on the same record.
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

def bothDeploy (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (B : ℝ → ℝ) (n : ℕ) :=
  let t := H.timePath X n ω
  H.directPath X n ω < B t / t ∧ H.latentPath X n ω < latentPrice t (log (B t))

def bothSafe (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (B : ℝ → ℝ) (n : ℕ) :=
  let t := H.timePath X n ω
  B t / t < H.directPath X n ω ∧ latentPrice t (log (B t)) < H.latentPath X n ω

namespace CostLaw

variable (h : H.CostLaw X ω B)
include h

theorem deploys : ∃ᶠ n in atTop, H.bothDeploy X ω B n := by
  have ht := h.boundary.grow.comp h.lil.grow
  refine ((h.low 0).and_eventually (ht.eventually (eventually_gt_atTop 0))).mono fun n hn => ?_
  have hd := hn.1.1
  have hl := hn.1.2
  rw [add_zero] at hd hl
  constructor
  · rwa [lt_div_iff₀ (zero_lt_two.trans_le (H.time_ge X n ω)), mul_comm]
  exact (latent_lt (Local.log_pos (H.designs X ω n))).mpr ((lt_log_iff_exp_lt hn.2).mpr hl)

theorem eventually_deploys (hs : UpperClass B) : ∀ᶠ n in atTop, H.bothDeploy X ω B n := by
  have ht := h.boundary.grow.comp h.lil.grow
  filter_upwards [h.upper hs 0, ht.eventually (eventually_gt_atTop 0)] with n hn hp
  obtain ⟨hd, hl⟩ := hn
  rw [add_zero] at hd hl
  constructor
  · rwa [lt_div_iff₀ (zero_lt_two.trans_le (H.time_ge X n ω)), mul_comm]
  exact (latent_lt (Local.log_pos (H.designs X ω n))).mpr ((lt_log_iff_exp_lt hp).mpr hl)

theorem safe_iff : (∃ᶠ n in atTop, H.bothSafe X ω B n) ↔ ¬UpperClass B := by
  constructor
  · intro he hs
    obtain ⟨n, hn, hh⟩ := (he.and_eventually (h.eventually_deploys hs)).exists
    exact hn.1.not_ge hh.1.le
  intro hs
  have ht := h.boundary.grow.comp h.lil.grow
  refine ((h.high hs 0).and_eventually
    (ht.eventually (eventually_gt_atTop 0))).mono fun n hn => ?_
  obtain ⟨⟨hd, hl⟩, hp⟩ := hn
  rw [add_zero] at hd hl
  constructor
  · rwa [div_lt_iff₀ (zero_lt_two.trans_le (H.time_ge X n ω)), mul_comm]
  exact (lt_latent (Local.log_pos (H.designs X ω n))).mpr ((log_lt_iff_lt_exp hp).mpr hl)

theorem deploy_iff : (∀ᶠ n in atTop, H.bothDeploy X ω B n) ↔ UpperClass B := by
  refine ⟨fun he => by_contra fun hs => ?_, h.eventually_deploys⟩
  obtain ⟨_, hn, hh⟩ := ((h.safe_iff.mpr hs).and_eventually he).exists
  exact hn.1.not_ge hh.1.le

end CostLaw

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem price_test (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    (hd : H.Bounded) (h : Boundary B) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      (∃ᶠ n in atTop, H.bothDeploy X ω B n) ∧
      ((∀ᶠ n in atTop, H.bothDeploy X ω B n) ↔ UpperClass B) ∧
      ((∃ᶠ n in atTop, H.bothSafe X ω B n) ↔ ¬UpperClass B) := by
  filter_upwards [(follows_fair hiid H).ae_cost_law hd h] with ω he ht
  exact ⟨(he ht).deploys, (he ht).deploy_iff, (he ht).safe_iff⟩

/-- At both leading endpoints there are arbitrarily late records
with simultaneous deployment and others with simultaneous safety. -/
theorem endpoint_prices (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (hd : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      (∃ᶠ n in atTop,
        let t := H.timePath X n ω
        H.directPath X n ω < 2 * log (log t) / t ∧
          H.latentPath X n ω < peakPrice t (log 2)) ∧
      (∃ᶠ n in atTop,
        let t := H.timePath X n ω
        2 * log (log t) / t < H.directPath X n ω ∧
          peakPrice t (log 2) < H.latentPath X n ω) := by
  filter_upwards [price_test hiid hd leading_boundary] with ω he ht
  have hp := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)).eventually
    (eventually_gt_atTop 0)
  have hf (t : ℝ) (ht : 0 < log (log t)) :
      peakPrice t (log 2) = latentPrice t (log (leading t)) := by
    rw [peakPrice, leading, Real.log_mul two_ne_zero ht.ne', add_comm]
  obtain ⟨hl, _, hh⟩ := he ht
  constructor
  · refine (hl.and_eventually hp).mono fun n hn => ?_
    dsimp only
    rw [hf _ hn.2]
    exact hn.1
  refine ((hh.mpr leading_diverges).and_eventually hp).mono fun n hn => ?_
  dsimp only
  rw [hf _ hn.2]
  exact hn.1

end Rati.SLT.DiscountProbe.ProbePlan
