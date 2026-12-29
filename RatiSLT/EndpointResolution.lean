/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExposureTilt
import RatiSLT.WeightedPrice

/-! # Resolution at a pure endpoint

The discrepancy is the distance in population mean. The
inverse resolution is the square root of the total squared
mismatch. No smoothness or shape constraint is imposed on
the distribution of individual signals.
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
variable {L s₀ : ℝ}
variable {t : ℝ}
variable {c : ℝ}
open SingularLearningTheory

theorem BoundedInfo.endpoint_scale (hi : BoundedInfo S) (hs : Pooled S 1) :
    EndpointScale S.pooledFamily (point high) meanGap (fun n => √(S.exposure n)) := by
  refine ⟨tendsto_sqrt_atTop.comp hs.exposure, continuous_meanGap.measurable, meanGap_nonneg,
    ?_, fun _ hc => hi.exposure_tilts hs hc⟩
  intro δ hδ
  obtain ⟨A, hA, hu⟩ := hi.endpoint_tv
  refine ⟨A / δ, div_pos hA hδ, ?_⟩
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0)] with n hn μ hh
  refine (hu n μ).trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
  have := sqrt_pos.mpr hn
  field_simp

variable {ρ : ProbabilityMeasure Population} {l q' : ℝ}

/-- The cost can be any continuous nonnegative population statistic
with the stated weighted volume exponents. -/
theorem BoundedInfo.posterior_quantiles (hi : BoundedInfo S) (hs : Pooled S 1)
    (hg : Continuous g) (hn : ∀ μ, 0 ≤ g μ)
    (hp : 0 < (ρ : Measure Population).real {point high})
    (hv : HasLLCExponentsOn (weightedPrior (ρ : Measure Population) g) univ meanGap l q')
    (hl : 0 < l) :
    let Q := fun n => S.pooled n (point high)
    let z := fun n => (S.pooledFamily n).posterior (ρ : Measure Population) g
    let R := fun n => laplaceScale l q' √(S.exposure n)
    ProbDist.QuantileScale Q z R ∧ ProbDist.SmallValues Q z R :=
  ⟨(hi.endpoint_scale hs).posterior_scale (.of_continuous hg) hn hv hp hl,
    (hi.endpoint_scale hs).posterior_small_values (.of_continuous hg) hn hv hp hl⟩

end Rati.SLT.DiscountProbe.FreshPanel
