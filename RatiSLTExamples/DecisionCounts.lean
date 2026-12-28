/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SupportedPath
import RatiSLTExamples.DecisionFrequency
import RatiSLTExamples.Schedules

/-! # Counting deployments by information or by observations

Every price in the switching regime has every subsequential
frequency from zero to one. This holds for information increments
under feedback, and for ordinary counts along decreasing schedules.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
open Tube NormalBand
variable {α : ℝ}

namespace SupportedPath
variable (h : H.SupportedPath X ω)
include h

theorem direct_iff (hw : ClockWeights (fun i => H.timePath X i ω) w) (a : ℝ) :
    AllFrequencies w (fun i => H.directPath X i ω < a / H.timePath X i ω) ↔ 1 < a := by
  simp_rw [direct_lt_level]
  refine ⟨fun he => ?_, h.direct_all hw⟩
  obtain ⟨i, hi, hu⟩ := (he.frequent.and_eventually h.toTypical.direct_strict).exists
  exact hu.trans hi

theorem latent_iff (hw : ClockWeights (fun i => H.timePath X i ω) w) (b : ℝ) :
    AllFrequencies w (fun i => H.latentPath X i ω < latentPrice (H.timePath X i ω) b) ↔
      -eulerMascheroniConstant - log 2 < b := by
  simp_rw [latent_lt_level]
  rw [← logShift_zero]
  refine ⟨fun he => ?_, h.latent_all hw⟩
  obtain ⟨i, hi, hu⟩ := (he.frequent.and_eventually h.approx.latent_strict).exists
  exact hu.trans hi

theorem leading (hw : ClockWeights (fun i => H.timePath X i ω) w) :
    AllFrequencies w (fun i => H.latentPath X i ω < 1 / log (H.timePath X i ω)) := by
  have he := (h.latent_iff hw 0).mpr (by rw [← logShift_zero]; exact SublogScore.logShift_neg)
  simpa only [latentPrice, zero_div, add_zero] using he

theorem reversal (hw : ClockWeights (fun i => H.timePath X i ω) w)
    (hab : below logShift b < below (fun z => 1 + z ^ 2) a) :
    AllFrequencies w (fun i => H.directPath X i ω < a / H.timePath X i ω ∧
      latentPrice (H.timePath X i ω) b < H.latentPath X i ω) ∧
    ∀ᶠ i in atTop, H.latentLevel X ω i ≤ b → H.directLevel X ω i < a := by
  simp_rw [direct_lt_level, lt_latent_level]
  exact ⟨h.direct_only_all hw hab, direct_report.ordered logShift_report
    h.toTypical.direct_approx h.toTypical.latent_approx hab⟩

theorem reverse_reversal (hw : ClockWeights (fun i => H.timePath X i ω) w)
    (hab : below (fun z => 1 + z ^ 2) a < below logShift b) :
    AllFrequencies w (fun i => H.latentPath X i ω < latentPrice (H.timePath X i ω) b ∧
      a / H.timePath X i ω < H.directPath X i ω) ∧
    ∀ᶠ i in atTop, H.directLevel X ω i ≤ a → H.latentLevel X ω i < b := by
  simp_rw [latent_lt_level, lt_direct_level]
  exact ⟨h.latent_only_all hw hab, logShift_report.ordered direct_report
    h.toTypical.latent_approx h.toTypical.direct_approx hab⟩

end SupportedPath

def powerPlan (α : ℝ) := fixed fun i => decay α (i + 1)

theorem power_bounded (ha : 0 ≤ α) : (powerPlan α).Bounded :=
  fun n _ => abs_decay_le_one ha (Nat.succ_pos n)

theorem power_time (α : ℝ) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    (powerPlan α).timePath X n ω = 2 + strength (cumulative (decay α) n) := rfl

theorem power_grows (ha : α ≤ 1 / 2) (X : ℕ → Ω → Bool) (ω : Ω) :
    (powerPlan α).Growing X ω :=
  tendsto_atTop_add_const_left _ 2 ((cumulative_decay_diverges_iff α).mpr ha)

theorem power_decreasing (ha : 0 ≤ α) (X : ℕ → Ω → Bool) (ω : Ω) :
    Antitone ((powerPlan α).infoStep X ω) := by
  intro i j hij
  change decay α (j + 1) ^ 2 ≤ decay α (i + 1) ^ 2
  rw [decay_sq, decay_sq]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    (neg_nonpos.mpr (by positivity))

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem power_supported (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    (ha : α ∈ Icc (0 : ℝ) (1 / 2)) :
    ∀ᵐ ω ∂P, (powerPlan α).SupportedPath X ω := by
  filter_upwards [(follows_fair hiid _).ae_supported (power_bounded ha.1)] with ω hh
  exact hh (power_grows ha.2 X ω)

/-- All three averages on exactly the same history, including at the
critical inverse square root schedule. -/
theorem power_frequencies (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    (ha : α ∈ Icc (0 : ℝ) (1 / 2)) :
    ∀ᵐ ω ∂P,
      let H := powerPlan α
      let p := fun i => H.latentPath X i ω < 1 / log (H.timePath X i ω)
      (∀ᶠ n in atTop, fraction (H.logStep X ω) p n ∈ Ioo (0.798662 : ℝ) 0.798663) ∧
      (∀ x, MapClusterPt x atTop (fraction (H.infoStep X ω) p) ↔ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, MapClusterPt x atTop (fraction Occupation.count p) ↔ x ∈ Icc (0 : ℝ) 1) := by
  filter_upwards [power_supported hiid ha] with ω h
  exact ⟨h.toCalibratedPath.leading_frequency, (h.leading h.info_weights).cluster,
    (h.leading (h.counts (power_decreasing ha.1 X ω))).cluster⟩

end Rati.SLT.DiscountProbe.ProbePlan
