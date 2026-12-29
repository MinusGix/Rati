/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LabelResampling

/-! # Ordered tests on unresolved parameters

We can check the direction of a test just by comparing parameters with
the same label. Neither a formula for the conditional prior nor a
numerical approximation to the limiting posterior is required.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : W → T} {b : W → ℝ}
variable [StandardBorelSpace W] [Nonempty W] (hL : Measurable L)

theorem pair_variance (hg : UnitCost ν g) :
    (∫ p, (g p.1 - g p.2) ^ 2 ∂labelPair ν hL) = 2 * labelRisk ν L g := by
  simp_rw [sq]
  rw [pair_difference hL hg hg,
    ← label_center hL hg hg (labelMean_unit hL hg) (labelMean_factors ν L g)]
  simp only [labelRisk, mse, sq]

theorem pair_same_iff (hg : UnitCost ν g) :
    (∀ᵐ p ∂labelPair ν hL, g p.1 = g p.2) ↔ Factors ν L g := by
  rw [← labelRisk_zero hL hg, ← mul_eq_zero_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    ← pair_variance hL hg]
  exact ((pair_left_unit hL hg).mse_zero (pair_right_unit hL hg)).symm

variable {Y : Stream → ℝ}

variable {D : Type*} [MeasurableSpace D] {Z : W × Stream → D}

theorem pair_gain_on (hg : UnitCost ν g) (hY : Measurable Y)
    (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1)
    (hz : Measurable Z)
    (hb' : Factors (M.joint ν) Z (labelMean ν L g ∘ Prod.fst))
    (hy' : Factors (M.joint ν) Z (Y ∘ Prod.snd)) :
    labelRisk (M.joint ν) Z (g ∘ Prod.fst) +
      (∫ p, (M.signal Y p.1 - M.signal Y p.2) * (g p.1 - g p.2) ∂labelPair ν hL) ^ 2 ≤
        labelRisk ν L g := by
  rw [pair_difference hL (M.unit_signal ν hY hy) hg, mul_pow]
  norm_num
  exact M.residual_gain_on hL hg hY hy hz hb' hy'

/-- Every unresolved target difference has a test difference with the
same sign. This is a condition on the sampling model. -/
theorem ordered_gain_on (hg : UnitCost ν g) (hY : Measurable Y)
    (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1)
    (hz : Measurable Z)
    (hb' : Factors (M.joint ν) Z (labelMean ν L g ∘ Prod.fst))
    (hy' : Factors (M.joint ν) Z (Y ∘ Prod.snd))
    (hd : ∀ᵐ p ∂labelPair ν hL, g p.1 ≠ g p.2 →
      0 < (M.signal Y p.1 - M.signal Y p.2) * (g p.1 - g p.2)) :
    labelRisk (M.joint ν) Z (g ∘ Prod.fst) < labelRisk ν L g ↔ ¬ Factors ν L g := by
  constructor
  · intro h hf
    rw [(labelRisk_zero hL hg).mpr hf] at h
    exact (labelRisk_nonneg _ _ _).not_gt h
  intro hn
  let q := M.signal Y
  let f (p : W × W) := (q p.1 - q p.2) * (g p.1 - g p.2)
  have hq := M.unit_signal ν hY hy
  have hi : Integrable f (labelPair ν hL) :=
    (pair_left_unit hL hq).int_mul_diff (pair_right_unit hL hq)
      ((pair_left_unit hL hg).integrable.sub (pair_right_unit hL hg).integrable)
  have hf : 0 ≤ᵐ[labelPair ν hL] f := by
    filter_upwards [hd] with p hp
    by_cases he : g p.1 = g p.2
    · simp [f, he]
    exact (hp he).le
  have hne : (∫ p, f p ∂labelPair ν hL) ≠ 0 := by
    intro he
    apply hn
    apply (pair_same_iff hL hg).mp
    filter_upwards [hd, (integral_eq_zero_iff_of_nonneg_ae hf hi).mp he] with p hp hp'
    exact by_contra fun hn => (hp hn).ne' hp'
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (sq_pos_of_ne_zero hne))
    (M.pair_gain_on hL hg hY hy hz hb' hy')

/-- Apply the ordered test to the entire stream. -/
theorem ordered_gain (hr : M.Reveals ν L) (hg : UnitCost ν g) (hY : Measurable Y)
    (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1)
    (hd : ∀ᵐ p ∂labelPair ν hL, g p.1 ≠ g p.2 →
      0 < (M.signal Y p.1 - M.signal Y p.2) * (g p.1 - g p.2)) :
    M.fullRisk ν g < labelRisk ν L g ↔ ¬ Factors ν L g := by
  exact M.ordered_gain_on hL hg hY hy measurable_snd
    ((hr.of_factors (labelMean_factors ν L g)).joint_eq (labelMean_unit hL hg).measurable)
    ⟨Y, hY, .rfl⟩ hd

/-- The experiment which gives the label and one test value. -/
def testRisk (ν : Measure W) (L : W → T) (Y : Stream → ℝ) (g : W → ℝ) :=
  labelRisk (M.joint ν) (fun p => (L p.1, Y p.2)) (g ∘ Prod.fst)

omit [StandardBorelSpace W] [Nonempty W] in
theorem baseline_available (hl : Factors (M.joint ν) Z (L ∘ Prod.fst)) (g : W → ℝ) :
    Factors (M.joint ν) Z (labelMean ν L g ∘ Prod.fst) := by
  obtain ⟨f, hf, he⟩ := labelMean_factors ν L g
  exact hl.trans ⟨f, hf, M.ae_fst he⟩

theorem test_gain (hg : UnitCost ν g) (hY : Measurable Y) (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1)
    (hd : ∀ᵐ p ∂labelPair ν hL, g p.1 ≠ g p.2 →
      0 < (M.signal Y p.1 - M.signal Y p.2) * (g p.1 - g p.2)) :
    M.testRisk ν L Y g < labelRisk ν L g ↔ ¬ Factors ν L g :=
  M.ordered_gain_on hL hg hY hy ((hL.comp measurable_fst).prodMk (hY.comp measurable_snd))
    (M.baseline_available ⟨Prod.fst, measurable_fst, .rfl⟩ g)
    ⟨Prod.snd, measurable_snd, .rfl⟩ hd

end Rati.SLT.BinaryEvidence.HistoryModel
