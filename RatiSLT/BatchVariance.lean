/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchCommon
import RatiSLT.TwoReportGates

/-!
# Exactly two questions for variance

Use two groups, asking the first for a mean and the second for a
second moment. No single question can do this, even with arbitrary
randomization, stage dependence and pointwise consistency.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open TwoReports

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {D : Type*} [MetricSpace D]
    {F : Population → D} {μ ν : Population} {g : Signal → ℝ}

/-- Variance of the latent type in the population. -/
def dispersion (μ : Population) := moment 2 μ - moment 1 μ ^ 2

theorem continuous_dispersion : Continuous dispersion :=
  (continuous_moment 2).sub ((continuous_moment 1).pow 2)

theorem point_dispersion (x : Signal) : dispersion (point x) = 0 := by
  simp [dispersion, point_moment]

theorem extremes_dispersion : dispersion extremes = 1 := by
  simp [dispersion, extremes_mean, extremes_second]

theorem dispersion_diff : dispersion extremes ≠ dispersion (point zeroSignal) := by
  rw [extremes_dispersion, point_dispersion]
  norm_num

/-- The obstruction is independent of the sample size, attenuation,
and link budget. It only uses a common question about one person. -/
theorem dispersion_not_one : ¬ OneQuestion L S.individual dispersion := by
  intro h
  obtain ⟨_, hg, _⟩ := reads_of_one continuous_dispersion dispersion_diff h
  have : PreconnectedSpace Signal := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨w, hw⟩ := hg.point extremes
  change dispersion (point w) = _ at hw
  rw [extremes_dispersion, point_dispersion] at hw
  exact zero_ne_one hw

theorem dispersion_needs_second (hs : Vanishing S) (h : Adaptive L S.individual dispersion) :
    LinkAvailable S L 2 := by
  apply link_available_of_adaptive hs h continuous_dispersion (by decide) _ dispersion_diff
  intro j hj
  interval_cases j
  · rw [moment_zero, moment_zero]
  rw [extremes_mean, point_moment]
  simp [zeroSignal]

theorem two_questions (hs : Vanishing S) (he : LinkAvailable S L 2)
    (hf : Continuous F) (h : ∀ μ ν, moment 1 μ = moment 1 ν → moment 2 μ = moment 2 ν →
      F μ = F ν) : Menu L S.individual Bool F := by
  have : Nonempty Population := ⟨neutral⟩
  let k (b : Bool) : ℕ := if b then 2 else 1
  have ht (b) : Readable L S.individual (moment (k b)) :=
    (he.lower (show k b ≤ 2 by cases b <;> decide)).readable hs
      (by cases b <;> decide)
  exact (Readable.menu ht).transfer (g := fun b => moment (k b))
    (fun _ => continuous_moment _) hf fun μ ν e => h μ ν (e false) (e true)

theorem dispersion_two_iff (hs : Vanishing S) :
    Menu L S.individual Bool dispersion ↔ LinkAvailable S L 2 := by
  refine ⟨fun h => dispersion_needs_second hs h.fixed.adaptive, fun he =>
    two_questions hs he continuous_dispersion ?_⟩
  intro μ ν h₁ h₂
  rw [dispersion, dispersion, h₁, h₂]

theorem dispersion_adaptive_iff (hs : Vanishing S) :
    Adaptive L S.individual dispersion ↔ Menu L S.individual Bool dispersion :=
  ⟨fun h => (dispersion_two_iff hs).mpr (dispersion_needs_second hs h),
    fun h => h.fixed.adaptive⟩

end Rati.SLT.DiscountProbe.FreshPanel
