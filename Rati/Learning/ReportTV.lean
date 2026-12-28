/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Screening

/-! # Total variation between sampling laws tilted by reports

The largest difference in retained shares is half the L¹ distance
between normalized weights. A deterministic event attains it, even
against rules allowed to randomize.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z U : Ω → ℝ} {a b t : ℝ}

def reportDifference (P : Measure Ω) (f g : Ω → ℝ) (ω : Ω) :=
  f ω / (∫ x, f x ∂P) - g ω / (∫ x, g x ∂P)

def reportTV (P : Measure Ω) (f g : Ω → ℝ) :=
  (∫ x, |reportDifference P f g x| ∂P) / 2

theorem reportTV_comm (P : Measure Ω) (f g : Ω → ℝ) : reportTV P f g = reportTV P g f := by
  simp only [reportTV, reportDifference, abs_sub_comm (f _ / _)]

namespace SamplingWeight

variable (hf : SamplingWeight P f) (hg : SamplingWeight P g)
include hf hg

theorem difference :
    Integrable (reportDifference P f g) P ∧ (∫ x, reportDifference P f g x ∂P) = 0 := by
  refine ⟨(hf.finite.div_const _).sub (hg.finite.div_const _), ?_⟩
  unfold reportDifference
  rw [integral_sub (hf.finite.div_const _) (hg.finite.div_const _),
    integral_div, integral_div, div_self hf.pos.ne', div_self hg.pos.ne', sub_self]

theorem contrast (hu : Retention U) :
    let d := reportDifference P f g
    Integrable (fun x => (2 * U x - 1) * d x) P ∧
    (∫ x, (2 * U x - 1) * d x ∂P) = 2 * (weightedMean P U f - weightedMean P U g) := by
  intro d
  obtain ⟨hd, hz⟩ := hf.difference hg
  have hu₁ := (hf.mul hu).div_const (∫ x, f x ∂P)
  have hu₂ := (hg.mul hu).div_const (∫ x, g x ∂P)
  have hi : Integrable (fun x => U x * d x) P := by
    simp only [d, reportDifference, mul_sub, ← mul_div_assoc]
    exact hu₁.sub hu₂
  simp only [sub_mul, one_mul, mul_assoc]
  refine ⟨(hi.const_mul _).sub hd, ?_⟩
  rw [integral_sub (hi.const_mul _) hd, hz, sub_zero, integral_const_mul]
  simp only [d, reportDifference, mul_sub, ← mul_div_assoc]
  rw [integral_sub hu₁ hu₂, integral_div, integral_div, mul_sub]
  rfl

theorem le_tv (hu : Retention U) :
    weightedMean P U f - weightedMean P U g ≤ reportTV P f g := by
  rw [reportTV, le_div_iff₀ zero_lt_two, mul_comm, ← (hf.contrast hg hu).2]
  refine integral_mono (hf.contrast hg hu).1 (hf.difference hg).1.abs fun x => ?_
  have hh : |2 * U x - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(hu.unit x).1, (hu.unit x).2]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_of_le_one_left (abs_nonneg _) hh))

theorem abs_le_tv (hu : Retention U) :
    |weightedMean P U f - weightedMean P U g| ≤ reportTV P f g := by
  rw [abs_sub_le_iff]
  exact ⟨hf.le_tv hg hu, (hg.le_tv hf hu).trans_eq (reportTV_comm _ _ _)⟩

theorem attain_tv :
    ∃ G : Set Ω, MeasurableSet G ∧ massShare P f G - massShare P g G = reportTV P f g := by
  let d := reportDifference P f g
  have hm := (hf.difference hg).1.aestronglyMeasurable
  let G := {x | 0 ≤ hm.mk d x}
  have hG : MeasurableSet G := measurableSet_le measurable_const hm.stronglyMeasurable_mk.measurable
  refine ⟨G, hG, ?_⟩
  rw [massShare_eq P _ hG, massShare_eq P _ hG, reportTV, eq_div_iff (two_ne_zero : (2 : ℝ) ≠ 0),
    mul_comm, ← (hf.contrast hg (Retention.event hG)).2]
  refine integral_congr_ae ?_
  filter_upwards [hm.ae_eq_mk] with x hx
  rw [hx]
  by_cases hh : 0 ≤ hm.mk (reportDifference P f g) x
  · simp [indicator_of_mem (show x ∈ G from hh), abs_of_nonneg hh]
    ring
  simp [indicator_of_notMem (show x ∉ G from hh), abs_of_neg (lt_of_not_ge hh)]

theorem tv_compare {h k : Ω → ℝ} (hh : SamplingWeight P h) (hk : SamplingWeight P k)
    {ε : ℝ} (ht : 0 ≤ t)
    (he : ∀ U : Ω → ℝ, Retention U →
      |(weightedMean P U f - weightedMean P U g) -
        t * (weightedMean P U h - weightedMean P U k)| < ε) :
    |reportTV P f g - t * reportTV P h k| < ε := by
  rw [abs_lt]
  constructor
  · obtain ⟨G, hm, hg'⟩ := hh.attain_tv hk
    rw [massShare_eq _ _ hm, massShare_eq _ _ hm] at hg'
    rw [← hg']
    exact (abs_lt.mp (he _ (Retention.event hm))).1.trans_le
      (sub_le_sub (hf.le_tv hg (Retention.event hm)) le_rfl)
  obtain ⟨G, hm, hg'⟩ := hf.attain_tv hg
  rw [massShare_eq _ _ hm, massShare_eq _ _ hm] at hg'
  rw [← hg']
  exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (hh.le_tv hk (Retention.event hm)) ht)).trans_lt (abs_lt.mp (he _ (Retention.event hm))).2

end SamplingWeight
end Rati.Learning
