/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuadraticDecision
import RatiSLT.RecoverableLabel

/-! # Optimal risk knowing a parameter label

The minimum is over measurable reports determined by the label up to
null sets. The minimizing function exists even for a nondiscrete label.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : W → T} {b : W → ℝ}

def labelMean (ν : Measure W) (L : W → T) (g : W → ℝ) :=
  ν[g | MeasurableSpace.comap L inferInstance]

def labelRisk (ν : Measure W) (L : W → T) (g : W → ℝ) :=
  mse ν g (labelMean ν L g)

omit [IsProbabilityMeasure ν] in
theorem Factors.observable (h : Factors ν L b) :
    AEStronglyMeasurable[MeasurableSpace.comap L inferInstance] b ν := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨r ∘ L, (hr.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable, he⟩

theorem labelMean_unit (hL : Measurable L) (hg : UnitCost ν g) :
    UnitCost ν (labelMean ν L g) :=
  hg.conditional hL.comap_le

omit [IsProbabilityMeasure ν] in
theorem labelMean_factors (ν : Measure W) (L : W → T) (g : W → ℝ) :
    Factors ν L (labelMean ν L g) := by
  have h : Measurable[MeasurableSpace.comap L inferInstance] (labelMean ν L g) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨b, hb, he⟩ := h.exists_eq_measurable_comp
  exact ⟨b, hb, .of_eq he⟩

omit [IsProbabilityMeasure ν] in
theorem labelRisk_nonneg (ν : Measure W) (L : W → T) (g : W → ℝ) :
    0 ≤ labelRisk ν L g :=
  mse_nonneg _ _ _

theorem labelRisk_le (hL : Measurable L) (hg : UnitCost ν g)
    (hb : UnitCost ν b) (hf : Factors ν L b) :
    labelRisk ν L g ≤ mse ν g b := by
  rw [hg.mse_split hL.comap_le hb hf.observable]
  exact le_add_of_nonneg_right (mse_nonneg _ _ _)

theorem labelRisk_zero (hL : Measurable L) (hg : UnitCost ν g) :
    labelRisk ν L g = 0 ↔ Factors ν L g := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := labelMean_factors ν L g
    exact ⟨b, hb, ((hg.mse_zero (labelMean_unit hL hg)).mp h).trans he⟩
  · intro h
    exact le_antisymm ((labelRisk_le hL hg hg h).trans_eq
      ((hg.mse_zero hg).mpr .rfl)) (labelRisk_nonneg _ _ _)

theorem labelRisk_pos (hL : Measurable L) (hg : UnitCost ν g) :
    0 < labelRisk ν L g ↔ ¬ Factors ν L g := by
  rw [← labelRisk_zero hL hg, lt_iff_le_and_ne, and_iff_right (labelRisk_nonneg _ _ _), ne_comm]

theorem labelRisk_mono {U : Type*} [MeasurableSpace U] {K : W → U}
    (hL : Measurable L) (hK : Measurable K) (hf : Factors ν L K) (hg : UnitCost ν g) :
    labelRisk ν L g ≤ labelRisk ν K g :=
  labelRisk_le hL hg (labelMean_unit hK hg) (hf.trans (labelMean_factors ν K g))

end Rati.SLT.BinaryEvidence.HistoryModel
