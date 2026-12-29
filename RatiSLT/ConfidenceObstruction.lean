/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExposureConfidence
import RatiSLT.ConfidenceLearning

/-! # A nonvanishing cost for exponential confidence in exposure

When the log confidence requirement is comparable to exposure,
acceptance cannot become rare throughout a fixed neighborhood.
Every finite measure assigning positive mass to every such
neighborhood imposes a positive lower bound.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
open SampleConversion.Rare
variable {U R : ℕ → ℝ}
open SingularLearningTheory
variable {l θ : ℝ} {ν : Measure Population} [IsFiniteMeasure ν]

theorem BoundedInfo.fixed_radius (hi : BoundedInfo S)
    (hu : Tendsto U atTop atTop) (a : ℝ) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, S.exposure n / U n ≤ a →
      ∀ d : S.Retained n → ProbDist Bool ℝ,
        1 - (S.pooledFamily n).uptake d (point high) ≤ exp (-U n) →
        ∀ μ, meanGap μ ≤ c⁻¹ → 1 / 2 ≤ (S.pooledFamily n).uptake d μ := by
  obtain ⟨A, hA, ha⟩ := hi.endpoint_secondMoment
  let b := max a 1
  have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_right _ _)
  let c := √(2 * A * b)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  have he := tendsto_exp_atTop.comp (hu.atTop_div_const zero_lt_two)
  filter_upwards [hu.eventually (eventually_gt_atTop 0),
    he.eventually (eventually_ge_atTop 4)] with n hn ht hx d hd μ hm
  have hl : S.exposure n ≤ b * U n := (div_le_iff₀ hn).mp (hx.trans (le_max_left a 1))
  apply uptake_of_confidence (P := S.pooledFamily n) (x := point high)
    (S.pooled_positive n _) d ht hd
  refine (ha n μ).trans (exp_le_exp.mpr ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hl hA.le)
    (pow_le_pow_left₀ (meanGap_nonneg μ) hm 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [inv_pow, show c ^ 2 = 2 * A * b from sq_sqrt (by positivity)]
  field_simp

theorem BoundedInfo.confidence_requires_exposure (hi : BoundedInfo S)
    (hu : Tendsto U atTop atTop)
    (hv : HasLLCExponentsOn ν univ meanGap l θ)
    {d : ∀ n, S.Retained n → ProbDist Bool ℝ}
    (hd : Confident S.pooledFamily (point high) U d)
    (ht : Tendsto (fun n => ∫ μ, (S.pooledFamily n).uptake (d n) μ ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => S.exposure n / U n) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨c, hc, hh⟩ := hi.fixed_radius hu a
  obtain ⟨b, hb, h⟩ := rescaled_volume_lower hv one_pos
  obtain ⟨t, h₁, h₂, h₃⟩ :=
    (h.and ((eventually_ge_atTop c).and laplaceScale_eventually_pos)).exists
  rw [one_mul] at h₁
  have hp := (mul_pos hb h₃).trans_le h₁
  filter_upwards [hh, hd, ht.eventually (gt_mem_nhds (half_pos hp))] with n hn he hy
  by_contra! hlt
  have hi' : Integrable ((S.pooledFamily n).uptake (d n)) ν :=
    (S.pooledFamily n).integrable_law_expect _ (fun y => d n y true)
  have h₄ (μ : Population) (hm : meanGap μ ≤ t⁻¹) :
      1 / 2 ≤ (S.pooledFamily n).uptake (d n) μ :=
    hn hlt.le _ he μ (hm.trans (inv_anti₀ hc h₂))
  have hl := setIntegral_mono_on (integrable_const _) hi'.integrableOn
    (measurableSet_le continuous_meanGap.measurable measurable_const) h₄
  rw [setIntegral_const, smul_eq_mul] at hl
  have hu' := hl.trans (integral_mono_measure Measure.restrict_le_self
    (.of_forall fun μ => ((S.pooledFamily n).uptake_mem (d n) μ).1) hi')
  linarith only [hy, hu']

end Rati.SLT.DiscountProbe.FreshPanel
