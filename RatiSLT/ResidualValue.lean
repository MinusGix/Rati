/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.HistoryRisk

/-! # Evidence left over after perfect identification of a label

A stream test witnesses the value of observations beyond their exactly
recoverable content. All quantities in the lower bound are integrals
over the prior and the sampling laws. No limiting posterior is needed.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : W → T} {b : W → ℝ}

variable {Y : Stream → ℝ} {c : W → ℝ}

/-- Conditional probability for an indicator, or mean for a general test. -/
def signal (Y : Stream → ℝ) (w : W) := ∫ s, Y s ∂M.stream w

theorem unit_signal (ν : Measure W) (hY : Measurable Y)
    (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1) : UnitCost ν (M.signal Y) := by
  refine ⟨(hY.stronglyMeasurable.integral_kernel (κ := M.kernel)).measurable,
    .of_forall fun w => ?_⟩
  have hu : UnitCost (M.stream w) Y := ⟨hY, .of_forall hy⟩
  exact ⟨integral_nonneg fun s => (hy s).1, (integral_mono hu.integrable
    (integrable_const (1 : ℝ)) (fun s => (hy s).2)).trans_eq (by simp)⟩

theorem signal_error (hg : UnitCost ν g) (hb : UnitCost ν b) (hY : Measurable Y)
    (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1) :
    (∫ p, (Y p.2 - 1 / 2) * (g p.1 - b p.1) ∂M.joint ν) =
      ∫ w, (M.signal Y w - 1 / 2) * (g w - b w) ∂ν := by
  have hu : UnitCost (M.joint ν) (Y ∘ Prod.snd) :=
    ⟨hY.comp measurable_snd, .of_forall fun p => hy p.2⟩
  have hi := hu.int_mul_diff (.half _) ((M.unit_fst hg).integrable.sub (M.unit_fst hb).integrable)
  simp only [Function.comp_apply, Pi.sub_apply] at hi
  rw [joint, Measure.integral_compProd hi]
  refine integral_congr_ae (.of_forall fun w => ?_)
  have hv : UnitCost (M.stream w) Y := ⟨hY, .of_forall hy⟩
  simp only [kernel_apply, integral_mul_const, integral_sub hv.integrable (integrable_const _),
    integral_const, probReal_univ, one_smul, signal]

/-- Product of a label-measurable report and the residual has mean zero. -/
theorem label_orthogonal (hL : Measurable L) (hg : UnitCost ν g)
    (hc : UnitCost ν c) (hf : Factors ν L c) :
    (∫ w, c w * (g w - labelMean ν L g w) ∂ν) = 0 := by
  have hz : UnitCost ν (fun _ => 0) := ⟨measurable_const, .of_forall fun _ => ⟨le_rfl, zero_le_one⟩⟩
  simpa only [labelMean, sub_zero] using
    hg.orthogonal hL.comap_le hc hz (hf.observable.sub aestronglyMeasurable_const)

theorem label_center (hL : Measurable L) (hg : UnitCost ν g)
    (hb : UnitCost ν b) (hc : UnitCost ν c) (hf : Factors ν L c) :
    (∫ w, (b w - c w) * (g w - labelMean ν L g w) ∂ν) =
      ∫ w, b w * (g w - labelMean ν L g w) ∂ν := by
  have hi := hg.integrable.sub (labelMean_unit hL hg).integrable
  have hint {a : W → ℝ} (ha : UnitCost ν a) :
      Integrable (fun w => a w * (g w - labelMean ν L g w)) ν :=
    ha.int_mul hi
  simp_rw [sub_mul]
  rw [integral_sub (hint hb) (hint hc), label_orthogonal hL hg hc hf, sub_zero]

variable {D : Type*} [MeasurableSpace D] {Z : W × Stream → D}

/-- Baseline knowledge and a test suffice for a gain. Z can contain
any further observations. -/
theorem residual_gain_on (hL : Measurable L) (hg : UnitCost ν g)
    (hY : Measurable Y) (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1) (hz : Measurable Z)
    (hb' : Factors (M.joint ν) Z (labelMean ν L g ∘ Prod.fst))
    (hy' : Factors (M.joint ν) Z (Y ∘ Prod.snd)) :
    labelRisk (M.joint ν) Z (g ∘ Prod.fst) +
      4 * (∫ w, M.signal Y w * (g w - labelMean ν L g w) ∂ν) ^ 2 ≤ labelRisk ν L g := by
  have hb := labelMean_unit hL hg
  have hu : UnitCost (M.joint ν) (Y ∘ Prod.snd) :=
    ⟨hY.comp measurable_snd, .of_forall fun p => hy p.2⟩
  have hi := (M.unit_fst hg).gain hz.comap_le (M.unit_fst hb) hb'.observable hu hy'.observable
  simp only [Function.comp_apply] at hi
  rw [M.signal_error hg hb hY hy, label_center hL hg (M.unit_signal ν hY hy)
    (.half ν) ⟨fun _ => 1 / 2, measurable_const, .rfl⟩,
    M.mse_fst hg.measurable hb.measurable] at hi
  exact hi

/-- A lower bound on improvement, using a single test of the history. -/
theorem residual_gain (h : M.Reveals ν L) (hL : Measurable L) (hg : UnitCost ν g)
    (hY : Measurable Y) (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1) :
    M.fullRisk ν g +
      4 * (∫ w, M.signal Y w * (g w - labelMean ν L g w) ∂ν) ^ 2 ≤ labelRisk ν L g := by
  exact M.residual_gain_on hL hg hY hy measurable_snd
    ((h.of_factors (labelMean_factors ν L g)).joint_eq (labelMean_unit hL hg).measurable)
    ⟨Y, hY, .rfl⟩

theorem centered_gain (h : M.Reveals ν L) (hL : Measurable L) (hg : UnitCost ν g)
    (hY : Measurable Y) (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1)
    (hc : UnitCost ν c) (hf : Factors ν L c) :
    M.fullRisk ν g + 4 * (∫ w, (M.signal Y w - c w) * (g w - labelMean ν L g w) ∂ν) ^ 2 ≤
      labelRisk ν L g := by
  rw [label_center hL hg (M.unit_signal ν hY hy) hc hf]
  exact M.residual_gain h hL hg hY hy

/-- The test can be asked to predict its own probability on a fresh
sample from the same parameter. Any uncertainty left by the label
gives a strict gain. -/
theorem forecast_gain (h : M.Reveals ν L) (hL : Measurable L)
    (hY : Measurable Y) (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1) :
    M.fullRisk ν (M.signal Y) + 4 * labelRisk ν L (M.signal Y) ^ 2 ≤
      labelRisk ν L (M.signal Y) := by
  have hg := M.unit_signal ν hY hy
  have hi := M.centered_gain h hL hg hY hy (labelMean_unit hL hg) (labelMean_factors ν L _)
  simpa only [labelRisk, mse, sq] using hi

/-- If the test moves in the direction of the label's prediction error,
it gives a strict improvement unless the target is already known. -/
theorem strict_gain (h : M.Reveals ν L) (hL : Measurable L) (hg : UnitCost ν g)
    (hY : Measurable Y) (hy : ∀ s, Y s ∈ Icc (0 : ℝ) 1)
    (hc : UnitCost ν c) (hf : Factors ν L c) (hn : ¬ Factors ν L g)
    (hd : ∀ᵐ w ∂ν, g w ≠ labelMean ν L g w →
      0 < (M.signal Y w - c w) * (g w - labelMean ν L g w)) :
    M.fullRisk ν g < labelRisk ν L g := by
  have hb := labelMean_unit hL hg
  let f (w : W) := (M.signal Y w - c w) * (g w - labelMean ν L g w)
  have hfi : Integrable f ν := (M.unit_signal ν hY hy).int_mul_diff hc
    (hg.integrable.sub hb.integrable)
  have hpos : 0 ≤ᵐ[ν] f := by
    filter_upwards [hd] with w hw
    by_cases e : g w = labelMean ν L g w
    · simp [f, e]
    exact (hw e).le
  have hne : (∫ w, f w ∂ν) ≠ 0 := by
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae hpos hfi).mp hz
    apply hn
    obtain ⟨r, hr, hr'⟩ := labelMean_factors ν L g
    refine ⟨r, hr, EventuallyEq.trans ?_ hr'⟩
    filter_upwards [he, hd] with w hw hw'
    exact by_contra fun hne => (hw' hne).ne' hw
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num) (sq_pos_of_ne_zero hne)))
    (M.centered_gain h hL hg hY hy hc hf)

/-- The time threshold is uniform over all label-based competitors.
The performance comparison is in prior-averaged risk. -/
theorem eventually_beats_label (hL : Measurable L) (hg : UnitCost ν g)
    (h : M.fullRisk ν g < labelRisk ν L g) :
    ∀ᶠ n in atTop, ∀ b, UnitCost ν b → Factors ν L b →
      (M.rows n).bayesLoss ν g < mse ν g b := by
  filter_upwards [(M.bayesLoss_limit hg).eventually (gt_mem_nhds h)] with n hn
  exact fun _ hb hf => lt_of_lt_of_le hn (labelRisk_le hL hg hb hf)

end Rati.SLT.BinaryEvidence.HistoryModel
