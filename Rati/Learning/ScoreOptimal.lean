/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScoreCut

/-! # Optimality and equality at a score cutoff

A strict score ranking makes threshold rules optimal even against
rules with more information. The equality condition identifies the
rule off the cutoff, including when the score has atoms.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z U : Ω → ℝ} {a b t : ℝ}

structure RankedReports (P : Measure Ω) (f g Z : Ω → ℝ) : Prop where
  first : SamplingWeight P f
  second : SamplingWeight P g
  positive : ∀ ω, 0 < f ω
  measurable : Measurable Z
  rank : ∀ x y, g x * f y ≤ f x * g y ↔ Z x ≤ Z y

namespace RankedReports

variable (h : RankedReports P f g Z) {ω : Ω}
include h

theorem ordered : OrderedReports P f g Z :=
  ⟨h.first, h.second, h.measurable, fun x y => (h.rank x y).mpr⟩

theorem strict {x y : Ω} : g x * f y < f x * g y ↔ Z x < Z y := by
  rw [← not_le, ← not_le (a := Z y), mul_comm (f x), mul_comm (g x), h.rank]

private theorem gap (hu : Retention U) (x ω : Ω) (t : ℝ) :
    0 ≤ (U x - scoreCut Z (Z ω) t x) * (g x * f ω - f x * g ω) ∧
      ((U x - scoreCut Z (Z ω) t x) * (g x * f ω - f x * g ω) = 0 ↔
        (Z x ≠ Z ω → U x = scoreCut Z (Z ω) t x)) := by
  rcases lt_trichotomy (Z x) (Z ω) with hl | he | hg
  · have hh := sub_neg.mpr (h.strict.mpr hl)
    rw [scoreCut_low hl]
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu.unit x).2) hh.le,
      by simp [mul_eq_zero, hh.ne, sub_eq_zero, hl.ne]⟩
  · have hh := ((h.rank x ω).mpr he.le).antisymm
      (by rw [mul_comm, mul_comm (g x)]; exact (h.rank ω x).mpr he.ge)
    simp [hh, he]
  have hh : 0 < g x * f ω - f x * g ω := by
    rw [sub_pos, mul_comm, mul_comm (g x)]
    exact h.strict.mpr hg
  rw [scoreCut_high hg, sub_zero]
  exact ⟨mul_nonneg (hu.unit x).1 hh.le, by simp [mul_eq_zero, hh.ne', hg.ne']⟩

private theorem integral_gap (hu : Retention U) (ω : Ω) (ht : t ∈ Icc (0 : ℝ) 1) :
    let V := scoreCut Z (Z ω) t
    let D := fun x => (U x - V x) * (g x * f ω - f x * g ω)
    Integrable D P ∧ (∫ x, D x ∂P) =
      (weightedMean P U g - weightedMean P V g) * (∫ x, g x ∂P) * f ω -
      (weightedMean P U f - weightedMean P V f) * (∫ x, f x ∂P) * g ω := by
  intro V D
  have hv : Retention V := Retention.cut h.measurable _ ht
  have hf : Integrable (fun x => U x * f x - V x * f x) P :=
    (h.first.mul hu).sub (h.first.mul hv)
  have hg : Integrable (fun x => U x * g x - V x * g x) P :=
    (h.second.mul hu).sub (h.second.mul hv)
  have he : D = fun x => (U x * g x - V x * g x) * f ω - (U x * f x - V x * f x) * g ω := by
    ext
    unfold D
    ring
  rw [he]
  refine ⟨(hg.mul_const _).sub (hf.mul_const _), ?_⟩
  rw [integral_sub (hg.mul_const _) (hf.mul_const _), integral_mul_const, integral_mul_const,
    integral_sub (h.second.mul hu) (h.second.mul hv),
    integral_sub (h.first.mul hu) (h.first.mul hv)]
  simp only [weightedMean, sub_mul, div_mul_cancel₀ _ h.first.pos.ne',
    div_mul_cancel₀ _ h.second.pos.ne']

theorem optimal (hu : Retention U) (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : weightedMean P (scoreCut Z (Z ω) t) f = weightedMean P U f) :
    let V := scoreCut Z (Z ω) t
    weightedMean P V g ≤ weightedMean P U g ∧
    (weightedMean P V g = weightedMean P U g ↔ ∀ᵐ x ∂P, Z x ≠ Z ω → U x = V x) := by
  intro V
  let D := fun x => (U x - V x) * (g x * f ω - f x * g ω)
  have hn : 0 ≤ᵐ[P] D := ae_of_all _ fun x => (h.gap hu x ω t).1
  have hi := h.integral_gap hu ω ht
  have he : (∫ x, D x ∂P) =
      (weightedMean P U g - weightedMean P V g) * ((∫ x, g x ∂P) * f ω) := by
    simpa only [ha, sub_self, zero_mul, sub_zero, mul_assoc] using hi.2
  have hp := mul_pos h.second.pos (h.positive ω)
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      ((integral_nonneg_of_ae hn).trans_eq he) hp)
  have hz := integral_eq_zero_iff_of_nonneg_ae hn hi.1
  rw [he, mul_eq_zero, or_iff_left hp.ne', sub_eq_zero, eq_comm] at hz
  rw [hz]
  exact eventually_congr (ae_of_all _ fun x => (h.gap hu x ω t).2)

end RankedReports
end Rati.Learning
