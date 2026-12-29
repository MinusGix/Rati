/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceScale
import RatiSLT.EndpointContiguity
import RatiSLT.ExposureTilt

/-! # How confidence changes the resolution of retained signs

At squared exposure B = U R², controlling misses at exp(-U)
makes 1/R the relevant radius. Only bounded information per
person is needed, even with varying panel and record sizes.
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

theorem BoundedInfo.confidence_tilts (hi : BoundedInfo S)
    (hr : Tendsto R atTop atTop) (he : ∀ᶠ n in atTop, S.exposure n = U n * R n ^ 2) :
    ∃ b : ℝ, ∀ᶠ n in atTop, ∃ f, Tilt (S.pooledFamily n) (point high) meanGap
      (U n * R n) (exp (b * U n)) f := by
  obtain ⟨L, hL, h⟩ := hi.per_record
  let A := 2 * cosh L ^ 2
  have hA : 0 < A := by have := cosh_pos L; unfold A; positivity
  have ht := ((tendsto_const_nhds (x := A)).div_atTop hr).mul_const (L ^ 2)
  rw [zero_mul] at ht
  refine ⟨8 * A ^ 2, ?_⟩
  filter_upwards [he, hr.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hp hh
  have hx : A / R n * (cosh L ^ 2)⁻¹ * S.exposure n / 2 = U n * R n := by
    have := cosh_pos L
    unfold A
    rw [hn]
    field_simp
  have hy : 8 * (A / R n) ^ 2 * S.exposure n = 8 * A ^ 2 * U n := by
    rw [hn, div_pow]
    field_simp
  rw [← hx, ← hy]
  exact exposure_tilt hL h (div_pos hA hp).le hh.le n

theorem BoundedInfo.confidence_scale (hi : BoundedInfo S)
    (hu : Tendsto U atTop atTop) (hr : Tendsto R atTop atTop)
    (he : ∀ᶠ n in atTop, S.exposure n = U n * R n ^ 2) :
    ConfidenceScale S.pooledFamily (point high) meanGap U R := by
  refine ⟨hu, hr, continuous_meanGap.measurable, meanGap_nonneg, fun n => S.pooled_positive n _,
    ?_, hi.confidence_tilts hr he⟩
  obtain ⟨A, hA, ha⟩ := hi.endpoint_secondMoment
  let c := √(2 * A)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [he, hu.eventually (eventually_ge_atTop 0),
    hr.eventually (eventually_gt_atTop 0)] with n hn hp ht μ hm
  refine (ha n μ).trans (exp_le_exp.mpr ?_)
  rw [hn]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (meanGap_nonneg μ) hm 2)
    (by positivity : 0 ≤ A * (U n * R n ^ 2))).trans_eq ?_
  rw [inv_pow, mul_pow, show c ^ 2 = 2 * A from sq_sqrt (by positivity)]
  field_simp

end Rati.SLT.DiscountProbe.FreshPanel
