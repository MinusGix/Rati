/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PricePowers
import RatiSLTExamples.CriticalPrices

/-! # The exact reciprocal repairs the critical disagreement

For the two-term price, almost every record has exactly one positive
score cutoff giving agreement by ordinary count. Replacing the two
terms by the reciprocal gives agreement at every positive cutoff.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
open SingularLearningTheory ProbabilityTheory
variable {a : ℝ}

theorem critical_order (X : ℕ → Ω → Bool) (ω : Ω) :
    HarmonicOrder (criticalPlan.infoStep X ω) := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, Eventually.of_forall fun i => ?_⟩
  rw [critical_step, mul_div_cancel₀ _ (by positivity : (i + 1 : ℝ) ≠ 0)]
  exact ⟨le_rfl, le_rfl⟩

theorem unique_leading : ∃! a : ℝ, 0 < a ∧ logShift a = 0 := by
  obtain ⟨a, ha, he⟩ := logShift_report.preimage SublogScore.logShift_neg.le
  have hp : 0 < a := lt_of_le_of_ne ha fun h => SublogScore.logShift_neg.ne (h.symm ▸ he)
  refine ⟨a, ⟨hp, he⟩, fun x hx => ?_⟩
  have hh : |x| = |a| := by
    rcases lt_trichotomy |x| |a| with h | h | h
    · exact False.elim ((logShift_report.lt.mpr h).ne (hx.2.trans he.symm))
    · exact h
    exact False.elim ((logShift_report.lt.mpr h).ne (he.trans hx.2.symm))
  rwa [abs_of_pos hx.1, abs_of_pos hp] at hh

theorem Typical.split_origin (h : H.Typical X ω) :
    ∀ᶠ i in atTop, ¬ H.splitPrice X ω 0 i := by
  filter_upwards [h.direct_strict, h.approx.latent_strict] with i hd hr
  rw [splitPrice_iff, sq, zero_mul, add_zero]
  exact fun hh => hh.elim (fun hu => hd.not_ge hu.1) (fun hu => hr.not_ge hu.1)

namespace HarmonicPath
variable (h : H.HarmonicPath X ω)
include h

theorem split_all (ha : 0 < a) (hb : logShift a ≠ 0) :
    AllFrequencies Occupation.count (H.splitPrice X ω a) := by
  have hy := series_below (k := 1) h.lil.grow (by norm_num : (0 : ℝ) < 1 / 4)
    (sq_pos_of_ne_zero hb)
  have he := h.toSlowPath.dwell_below ha (by constructor <;> norm_num) hy
  have hp : Dwell (fun i => H.timePath X i ω) (H.splitPrice X ω a) := by
    apply he.mono
    filter_upwards with i hi
    have hh := hi.2
    rw [priceSeries_one] at hh
    rw [splitPrice_iff]
    exact Or.inl ⟨hi.1.le, ((lt_latent_level H X ω i _).mp hh).le⟩
  have hd : 1 + (0 : ℝ) ^ 2 < 1 + a ^ 2 := by nlinarith only [sq_pos_of_pos ha]
  have hl : logShift 0 < logShift a :=
    logShift_report.lt.mpr (by rwa [abs_zero, abs_of_pos ha])
  have hu := (StableAt.lt direct_report.continuous h.toTypical.direct_approx hd).and
    (StableAt.lt logShift_report.continuous h.toTypical.latent_approx hl)
  refine hp.all (h.toSlowPath.stable (hu.mono fun i hi hh => ?_)) h.toSupportedPath.clock
    (harmonic_gain h.order)
  rw [splitPrice_iff] at hh
  exact hh.elim (fun he => hi.2.not_ge he.2) (fun he => hi.1.not_ge he.2)

theorem split_iff (ha : 0 ≤ a) :
    Tendsto (fraction Occupation.count (H.splitPrice X ω a)) atTop (𝓝 0) ↔
      a = 0 ∨ logShift a = 0 := by
  constructor
  · intro he
    by_contra! hh
    exact (h.split_all (lt_of_le_of_ne ha (Ne.symm hh.1)) hh.2).not_tendsto 0 he
  rintro (rfl | he)
  · apply count_weights.mean_zero
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.toTypical.split_origin] with i hi
    simp only [hi, ite_false]
  have hp : 0 < a := lt_of_le_of_ne ha fun he' => SublogScore.logShift_neg.ne (he'.symm ▸ he)
  have hu := h.reciprocal hp
  unfold splitPrice
  simpa only [conflict, reciprocalPrice, he, latentPrice, zero_div, sub_zero, add_zero] using hu

end HarmonicPath

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem critical_harmonic (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, criticalPlan.HarmonicPath X ω := by
  filter_upwards [(follows_fair hiid criticalPlan).ae_harmonic (power_bounded (by norm_num))]
    with ω hh using hh (critical_order X ω)

theorem critical_reciprocal (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ a > (0 : ℝ),
      let H := criticalPlan
      let F := fraction Occupation.count (H.splitPrice X ω a)
      Tendsto (fraction Occupation.count (fun i =>
        H.conflict X ω i ((1 + a ^ 2) / H.timePath X i ω)
          (reciprocalPrice (H.timePath X i ω) (logShift a)))) atTop (𝓝 0) ∧
      (Tendsto F atTop (𝓝 0) ↔ logShift a = 0) ∧
      (logShift a ≠ 0 → ∀ x, MapClusterPt x atTop F ↔ x ∈ Icc (0 : ℝ) 1) := by
  filter_upwards [critical_harmonic hiid] with ω h a ha
  exact ⟨h.reciprocal ha, (h.split_iff ha.le).trans (or_iff_right ha.ne'),
    fun he => (h.split_all ha he).cluster⟩

end Rati.SLT.DiscountProbe.ProbePlan
