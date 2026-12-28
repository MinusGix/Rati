/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Gaussian mass of an interval of absolute scores -/

noncomputable section
namespace Rati.SLT.NormalBand
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {a b c : ℝ}

def mass (a b : ℝ) := (gaussianReal 0 1).real {z | a < |z| ∧ |z| < b}

theorem interval (hab : a ≤ b) : (gaussianReal 0 1).real (Ioo a b) =
    ∫ z in a..b, gaussianPDFReal 0 1 z := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg _ _ _),
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

theorem mass_eq (ha : 0 ≤ a) (hab : a ≤ b) :
    mass a b = 2 * ∫ z in a..b, gaussianPDFReal 0 1 z := by
  have he : {z | a < |z| ∧ |z| < b} = Ioo a b ∪ Ioo (-b) (-a) := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_Ioo]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      constructor
      · exact Or.inl
      exact fun h => h.resolve_right fun h' => by linarith [h'.2]
    rw [abs_of_nonpos hz]
    constructor
    · exact fun h => Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
    intro h
    have h' := h.resolve_left fun h' => by linarith [h'.1]
    exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
  have hd : Disjoint (Ioo a b) (Ioo (-b) (-a)) :=
    disjoint_left.mpr fun _ hx hy => by linarith [hx.1, hy.2]
  rw [mass, he, measureReal_union hd measurableSet_Ioo, interval hab, interval (neg_le_neg hab),
    ← intervalIntegral.integral_comp_neg, two_mul]
  simp only [gaussianPDFReal, sub_zero, neg_sq]

theorem pdf_continuous : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

theorem shift_lt (ha : 0 < a) (hb : 0 < b) : mass a (a + b) < mass 0 b := by
  have he (x : ℝ) (hx : 0 ≤ x) : gaussianPDFReal 0 1 (a + x) < gaussianPDFReal 0 1 x := by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one]
    have := Real.pi_pos
    have h : x ^ 2 < (a + x) ^ 2 :=
      pow_lt_pow_left₀ (lt_add_of_pos_left _ ha) hx (by decide)
    gcongr
  rw [mass_eq ha.le (le_add_of_nonneg_right hb.le), mass_eq le_rfl hb.le,
    mul_lt_mul_iff_right₀ zero_lt_two]
  have ht := intervalIntegral.integral_comp_add_left (a := 0) (b := b) (gaussianPDFReal 0 1) a
  rw [add_zero] at ht
  rw [← ht]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hb
    (pdf_continuous.comp (continuous_const.add continuous_id)).continuousOn
    pdf_continuous.continuousOn (fun _ hx => (he _ hx.1.le).le)
    ⟨0, left_mem_Icc.mpr hb.le, he _ le_rfl⟩

theorem pos (ha : 0 ≤ a) (hab : a < b) : 0 < mass a b := by
  rw [mass_eq ha hab.le]
  exact mul_pos zero_lt_two (intervalIntegral.integral_pos hab pdf_continuous.continuousOn
    (fun _ _ => gaussianPDFReal_nonneg _ _ _)
    ⟨a, left_mem_Icc.mpr hab.le, gaussianPDFReal_pos _ _ _ one_ne_zero⟩)

theorem add (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    mass a b + mass b c = mass a c := by
  rw [mass_eq ha hab, mass_eq (ha.trans hab) hbc, mass_eq ha (hab.trans hbc), ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (pdf_continuous.intervalIntegrable _ _)
      (pdf_continuous.intervalIntegrable _ _)]

theorem strict (ha : 0 ≤ a) (hab : a < b) : mass 0 a < mass 0 b := by
  rw [← add le_rfl ha hab.le]
  exact lt_add_of_pos_right _ (pos ha hab)

theorem lt_one (hb : 0 ≤ b) : mass 0 b < 1 :=
  (strict hb (lt_add_one _)).trans_le measureReal_le_one

theorem tends_one : Tendsto (mass 0) atTop (𝓝 1) := by
  let s := fun b : ℝ => {z : ℝ | 0 < |z| ∧ |z| < b}
  have hm : Monotone s := fun _ _ h _ hx => ⟨hx.1, hx.2.trans_le h⟩
  have hu : ⋃ b, s b = ({0}ᶜ : Set ℝ) := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨_, hx⟩ => abs_pos.mp hx.1, fun hx => ⟨|x| + 1, abs_pos.mpr hx, lt_add_one _⟩⟩
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have he := tendsto_measure_iUnion_atTop (μ := gaussianReal 0 1) hm
  rw [hu, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
    measure_singleton, tsub_zero, measure_univ] at he
  have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp he
  rw [ENNReal.toReal_one] at ht
  exact ht

theorem realize (ha : 0 < a) (ha' : a < 1) : ∃ b > 0, mass 0 b = a := by
  obtain ⟨u, hu, hu'⟩ := (tends_one.eventually (lt_mem_nhds ha') |>.and
    (eventually_ge_atTop 0)).exists
  have hc : ContinuousOn (mass 0) (Icc 0 u) := by
    refine ((continuous_const (y := (2 : ℝ))).mul (intervalIntegral.continuous_primitive
      (μ := volume) pdf_continuous.intervalIntegrable 0)).continuousOn.congr ?_
    exact fun b hb => mass_eq le_rfl hb.1
  have hz : mass 0 0 = 0 := by rw [mass_eq le_rfl le_rfl]; simp
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc hu' hc (show a ∈ Icc _ _ from
    ⟨hz.trans_le ha.le, hu.le⟩)
  exact ⟨b, lt_of_le_of_ne hb.1 fun h => ha.ne (hz.symm.trans ((congrArg (mass 0) h).trans he)), he⟩

theorem centered (b : ℝ) : mass 0 b = (gaussianReal 0 1).real {z | |z| < b} := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine measureReal_congr ?_
  have h : ∀ᵐ z ∂gaussianReal 0 1, z ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [h] with z hz
  exact and_iff_right (abs_pos.mpr hz)

end Rati.SLT.NormalBand
