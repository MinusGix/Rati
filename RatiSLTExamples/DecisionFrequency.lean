/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogOccupation
import RatiSLT.ReportFrequency
import RatiSLT.LatentBounds
import RatiSLTExamples.Switching

/-! # How often do two learners deploy or disagree on one fair record?

A decision at count i receives weight log(t_{i+1}) − log(t_i).
The limiting formulas hold uniformly in the price parameters.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
open NormalBand

theorem direct_lt_level (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) (b : ℝ) :
    H.directPath X i ω < b / H.timePath X i ω ↔ H.directLevel X ω i < b := by
  rw [lt_div_iff₀ (zero_lt_two.trans_le (H.time_ge X i ω)), mul_comm, directLevel]

theorem lt_direct_level (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) (b : ℝ) :
    b / H.timePath X i ω < H.directPath X i ω ↔ b < H.directLevel X ω i := by
  rw [div_lt_iff₀ (zero_lt_two.trans_le (H.time_ge X i ω)), mul_comm, directLevel]

theorem latent_lt_level (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) (b : ℝ) :
    H.latentPath X i ω < latentPrice (H.timePath X i ω) b ↔ H.latentLevel X ω i < b :=
  latent_lt (Real.log_pos (one_lt_two.trans_le (H.time_ge X i ω)))

theorem lt_latent_level (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) (b : ℝ) :
    latentPrice (H.timePath X i ω) b < H.latentPath X i ω ↔ b < H.latentLevel X ω i :=
  lt_latent (Real.log_pos (one_lt_two.trans_le (H.time_ge X i ω)))

namespace CalibratedPath

variable (h : H.CalibratedPath X ω)
include h

theorem direct_rates : ThresholdCurve atTop (fun n b =>
    fraction (H.logStep X ω) (fun i => H.directPath X i ω < b / H.timePath X i ω) n)
    (below (fun z => 1 + z ^ 2)) 1 := by
  simp_rw [direct_lt_level]
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
    direct_report.frequency h.weights h.direct

theorem latent_rates : ThresholdCurve atTop (fun n b =>
    fraction (H.logStep X ω) (fun i => H.latentPath X i ω < latentPrice (H.timePath X i ω) b) n)
    (below logShift) (-eulerMascheroniConstant - log 2) := by
  simp_rw [latent_lt_level]
  rw [← logShift_zero]
  exact logShift_report.frequency h.weights h.latent

theorem direct_only : TendstoUniformly (fun n (p : ℝ × ℝ) =>
    fraction (H.logStep X ω) (fun i => H.directPath X i ω < p.1 / H.timePath X i ω ∧
      latentPrice (H.timePath X i ω) p.2 < H.latentPath X i ω) n)
    (fun p => max 0 (below (fun z => 1 + z ^ 2) p.1 - below logShift p.2)) atTop := by
  simp_rw [direct_lt_level, lt_latent_level]
  exact direct_report.disagreement logShift_report h.weights h.joint

theorem latent_only : TendstoUniformly (fun n (p : ℝ × ℝ) =>
    fraction (H.logStep X ω) (fun i => H.latentPath X i ω < latentPrice (H.timePath X i ω) p.1 ∧
      p.2 / H.timePath X i ω < H.directPath X i ω) n)
    (fun p => max 0 (below logShift p.1 - below (fun z => 1 + z ^ 2) p.2)) atTop := by
  simp_rw [latent_lt_level, lt_direct_level]
  have hh := h.joint
  unfold SampleLimit at hh
  exact logShift_report.disagreement direct_report h.weights (hh.continuous_comp continuous_swap)

theorem leading_frequency : ∀ᶠ n in atTop, fraction (H.logStep X ω)
    (fun i => H.latentPath X i ω < 1 / log (H.timePath X i ω)) n ∈
      Ioo (0.798662 : ℝ) 0.798663 := by
  simpa only [latentPrice, zero_div, add_zero, mem_Ioo] using
    (h.latent_rates.uniform.tendsto_at 0).eventually (Ioo_mem_nhds below_leading.1 below_leading.2)

theorem mean_frequency : ∀ᶠ n in atTop, fraction (H.logStep X ω)
    (fun i => H.latentPath X i ω < latentPrice (H.timePath X i ω) (-eulerMascheroniConstant)) n ∈
      Ioo (0.624754 : ℝ) 0.624755 :=
  (h.latent_rates.uniform.tendsto_at _).eventually (Ioo_mem_nhds below_mean.1 below_mean.2)

theorem matched : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ a ≥ 0,
    fraction (H.logStep X ω) (fun i =>
      (H.directLevel X ω i ≤ 1 + a ^ 2 ∧ logShift a ≤ H.latentLevel X ω i) ∨
      (H.latentLevel X ω i ≤ logShift a ∧ 1 + a ^ 2 ≤ H.directLevel X ω i)) n < ε := by
  intro ε he
  filter_upwards [direct_report.matched logShift_report h.weights h.joint ε he] with n hn a ha
  exact hn (1 + a ^ 2) (logShift a)
    ((direct_report.at_value ha).trans (logShift_report.at_value ha).symm)

end CalibratedPath

end Rati.SLT.DiscountProbe.ProbePlan
