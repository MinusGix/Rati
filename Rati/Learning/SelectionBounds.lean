/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionMean
import Mathlib.Topology.Order.IntermediateValue

/-! # Sharp bounds for means under selective reporting

Each observation has a minimum probability W of being selected.
To minimize the reported mean, include observations below a threshold
with certainty and select the rest at the minimum probability. The
optimal threshold equals the resulting mean. The loss can be signed.
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W U V : Ω → ℝ} {x y w v : ℝ}

def cutoff (x w v : ℝ) := if v ≤ x then 1 else w

def residual (x w v : ℝ) := min (v - x) ((v - x) * w)

def balance (P : Measure Ω) (W V : Ω → ℝ) (x : ℝ) :=
  ∫ ω, residual x (W ω) (V ω) ∂P

def minimum (P : Measure Ω) (W V : Ω → ℝ) := Function.invFun (balance P W V) 0

def optimal (P : Measure Ω) (W V : Ω → ℝ) (ω : Ω) :=
  cutoff (minimum P W V) (W ω) (V ω)

theorem cutoff_mem (hw : w ≤ 1) (x v : ℝ) : cutoff x w v ∈ Icc w 1 := by
  unfold cutoff
  split <;> simp [hw]

theorem residual_eq (hw : w ≤ 1) (x v : ℝ) :
    residual x w v = (v - x) * cutoff x w v := by
  unfold residual cutoff
  split
  next h =>
    rw [mul_one]
    have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hw)
    exact min_eq_left (by linarith only [he])
  next h =>
    exact min_eq_right (mul_le_of_le_one_right (sub_nonneg.mpr (le_of_not_ge h)) hw)

theorem residual_le {u : ℝ} (hu : u ∈ Icc w 1) (x v : ℝ) :
    residual x w v ≤ (v - x) * u := by
  rcases le_total v x with he | he
  · refine (min_le_left _ _).trans ?_
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sub_nonneg.mpr hu.2)]
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr he))

structure Problem (P : Measure Ω) (W V : Ω → ℝ) : Prop where
  floor_meas : Measurable W
  floor_mem : ∀ ω, W ω ∈ Ioc (0 : ℝ) 1
  loss_meas : Measurable V
  loss : Integrable V P

namespace Problem

variable (h : Problem P W V)
include h

theorem weight (hm : Measurable U) (hu : ∀ ω, U ω ∈ Icc (W ω) 1) : MeanWeight P V U := by
  have hp (ω) := (h.floor_mem ω).1.trans_le (hu ω).1
  have hn (ω) : ‖U ω‖ ≤ 1 := (Real.norm_of_nonneg (hp ω).le).trans_le (hu ω).2
  have hi := (integrable_const (μ := P) (1 : ℝ)).mono'
    hm.aestronglyMeasurable (ae_of_all _ hn)
  refine ⟨hi, h.loss.norm.mono' (h.loss.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_), ?_⟩
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hn ω)
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hp ω).le) hi,
    show Function.support U = univ from eq_univ_of_forall fun ω => (hp ω).ne', measure_univ]
  exact zero_lt_one

theorem floor : MeanWeight P V W :=
  h.weight h.floor_meas (fun ω => ⟨le_rfl, (h.floor_mem ω).2⟩)

omit [IsProbabilityMeasure P] in
theorem measurable_cutoff (x : ℝ) : Measurable fun ω => cutoff x (W ω) (V ω) :=
  measurable_const.ite (measurableSet_le h.loss_meas measurable_const) h.floor_meas

theorem at_cutoff (x : ℝ) : MeanWeight P V (fun ω => cutoff x (W ω) (V ω)) :=
  h.weight (h.measurable_cutoff x) (fun ω => cutoff_mem (h.floor_mem ω).2 _ _)

theorem integrable_residual (x : ℝ) :
    Integrable (fun ω => residual x (W ω) (V ω)) P := by
  simp only [fun ω => residual_eq (h.floor_mem ω).2 x (V ω), sub_mul]
  exact (h.at_cutoff x).report.sub ((h.at_cutoff x).weight.const_mul x)

theorem balance_le (hm : Measurable U) (hu : ∀ ω, U ω ∈ Icc (W ω) 1) (x : ℝ) :
    balance P W V x ≤ (∫ ω, V ω * U ω ∂P) - x * ∫ ω, U ω ∂P := by
  have hw := h.weight hm hu
  rw [← integral_const_mul, ← integral_sub hw.report (hw.weight.const_mul x)]
  refine integral_mono (h.integrable_residual x) (hw.report.sub (hw.weight.const_mul x)) ?_
  intro ω
  simpa only [Pi.sub_apply, sub_mul] using residual_le (hu ω) x (V ω)

theorem balance_eq (x : ℝ) :
    balance P W V x = (∫ ω, V ω * cutoff x (W ω) (V ω) ∂P) -
      x * ∫ ω, cutoff x (W ω) (V ω) ∂P := by
  simp only [balance, fun ω => residual_eq (h.floor_mem ω).2 x (V ω), sub_mul]
  rw [integral_sub (h.at_cutoff x).report ((h.at_cutoff x).weight.const_mul x), integral_const_mul]


/-- The slope in magnitude is between the mean floor and one. -/
theorem slope (hxy : x ≤ y) :
    (y - x) * (∫ ω, W ω ∂P) ≤ balance P W V x - balance P W V y ∧
      balance P W V x - balance P W V y ≤ y - x := by
  constructor
  · have hh := h.balance_le (h.measurable_cutoff x)
      (fun ω => cutoff_mem (h.floor_mem ω).2 x (V ω)) y
    have he := integral_mono h.floor.weight (h.at_cutoff x).weight
      (fun ω => (cutoff_mem (h.floor_mem ω).2 x (V ω)).1)
    linarith only [h.balance_eq x, hh, mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hxy)]
  have hh := h.balance_le (h.measurable_cutoff y)
    (fun ω => cutoff_mem (h.floor_mem ω).2 y (V ω)) x
  have he := integral_mono (h.at_cutoff y).weight (integrable_const 1)
    (fun ω => (cutoff_mem (h.floor_mem ω).2 y (V ω)).2)
  rw [integral_const, probReal_univ, one_smul] at he
  linarith only [h.balance_eq y, hh, mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hxy)]

theorem strict : StrictAnti (balance P W V) := by
  intro x y hxy
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hxy) h.floor.pos).trans_le (h.slope hxy.le).1)

theorem continuous : Continuous (balance P W V) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total y x with hyx | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.strict.antitone hyx))]
    exact (h.slope hyx).2.trans_lt (by linarith only [(abs_lt.mp hy).1])
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h.strict.antitone hyx))]
  exact (h.slope hyx).2.trans_lt (abs_lt.mp hy).2

theorem minimum_eq : balance P W V (minimum P W V) = 0 := by
  apply Function.invFun_eq
  let b := |balance P W V 0| / ∫ ω, W ω ∂P
  have hp := h.floor.pos
  have hb : 0 ≤ b := div_nonneg (abs_nonneg _) hp.le
  have he : b * (∫ ω, W ω ∂P) = |balance P W V 0| := div_mul_cancel₀ _ hp.ne'
  have hl : 0 ≤ balance P W V (-b) := by
    linarith only [(h.slope (neg_nonpos.mpr hb)).1, he, neg_le_abs (balance P W V 0)]
  have hu : balance P W V b ≤ 0 := by
    linarith only [(h.slope hb).1, he, le_abs_self (balance P W V 0)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (neg_le_self hb) h.continuous.continuousOn
    (show 0 ∈ Icc (balance P W V b) (balance P W V (-b)) by
      exact ⟨hu, hl⟩)
  exact ⟨x, hx⟩

theorem optimal_eq : weightedMean P V (optimal P W V) = minimum P W V := by
  unfold optimal
  rw [weightedMean, div_eq_iff (h.at_cutoff _).pos.ne']
  exact sub_eq_zero.mp ((h.balance_eq _).symm.trans h.minimum_eq)

theorem lower (hm : Measurable U) (hu : ∀ ω, U ω ∈ Icc (W ω) 1) :
    minimum P W V ≤ weightedMean P V U := by
  rw [weightedMean, le_div_iff₀ (h.weight hm hu).pos]
  exact sub_nonneg.mp (h.minimum_eq.symm.trans_le (h.balance_le hm hu _))

theorem minimum_le_mean : minimum P W V ≤ ∫ ω, V ω ∂P := by
  have he := h.lower (measurable_const (a := 1)) (fun ω => ⟨(h.floor_mem ω).2, le_rfl⟩)
  simpa only [weightedMean, mul_one, integral_const, probReal_univ, one_smul, div_one] using he

theorem minimum_lt : minimum P W V < x ↔ balance P W V x < 0 := by
  rw [← h.minimum_eq, h.strict.lt_iff_gt]

theorem lt_minimum : x < minimum P W V ↔ 0 < balance P W V x := by
  rw [← h.minimum_eq, h.strict.lt_iff_gt]


/-- Ties at the threshold are free. Away from ties every optimizer
must take the indicated extreme value, up to null sets. -/
theorem optimal_iff (hm : Measurable U) (hu : ∀ ω, U ω ∈ Icc (W ω) 1) :
    weightedMean P V U = minimum P W V ↔
    ∀ᵐ ω ∂P, V ω ≠ minimum P W V → U ω = optimal P W V ω := by
  let x := minimum P W V
  have hw := h.weight hm hu
  have hy : Integrable (fun ω => (V ω - x) * U ω) P := by
    simp only [sub_mul]
    exact hw.report.sub (hw.weight.const_mul x)
  have he : (∫ ω, (V ω - x) * U ω ∂P) = (∫ ω, V ω * U ω ∂P) - x * ∫ ω, U ω ∂P := by
    simp only [sub_mul]
    rw [integral_sub hw.report (hw.weight.const_mul x), integral_const_mul]
  have heq := integral_eq_iff_of_ae_le (h.integrable_residual x) hy
    (ae_of_all _ fun ω => residual_le (hu ω) x (V ω))
  change balance P W V x = _ ↔ _ at heq
  rw [show balance P W V x = 0 from h.minimum_eq, he, eq_comm, sub_eq_zero] at heq
  rw [weightedMean, div_eq_iff hw.pos.ne', heq]
  constructor
  · intro hh
    filter_upwards [hh] with ω hω hv
    rw [residual_eq (h.floor_mem ω).2] at hω
    exact (mul_left_cancel₀ (sub_ne_zero.mpr hv) hω).symm
  intro hh
  filter_upwards [hh] with ω hω
  rw [residual_eq (h.floor_mem ω).2]
  rcases eq_or_ne (V ω) x with hv | hv
  · simp [hv]
  rw [hω hv]
  rfl

end Problem
end Rati.Learning.Selection
