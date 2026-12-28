/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Empirical

/-! # Uniform exponential moments on the sample space

The bound is eventual in sample size. Its constants are uniform in the
threshold. No independence between statistics on the same sample is assumed.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y Z : ℕ → Ω → ℝ} {p q : ℝ}

/-- A common upper bound on the exponential moments for all large samples. -/
structure BoundedExpMoment (P : Measure Ω) (Y : ℕ → Ω → ℝ) (p : ℝ) : Prop where
  pos : 0 < p
  bound : ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
    Integrable (fun ω => Real.exp (p * Y n ω)) P ∧ (∫ ω, Real.exp (p * Y n ω) ∂P) ≤ M

namespace BoundedExpMoment

theorem of_le (h : BoundedExpMoment P Y p) (hq : 0 < q) {C : ℝ}
    (hm : ∀ᶠ n in atTop, AEMeasurable (Z n) P)
    (hZ : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, q * Z n ω ≤ C + p * Y n ω) :
    BoundedExpMoment P Z q := by
  obtain ⟨M, hM, ht⟩ := h.bound
  refine ⟨hq, Real.exp C * M, by positivity, ?_⟩
  filter_upwards [ht, hm, hZ] with n hn hmn he
  have hle : ∀ᵐ ω ∂P, Real.exp (q * Z n ω) ≤ Real.exp C * Real.exp (p * Y n ω) := by
    filter_upwards [he] with ω hω
    rw [← Real.exp_add, Real.exp_le_exp]
    exact hω
  have hi := hn.1.const_mul (Real.exp C)
  have hj : Integrable (fun ω => Real.exp (q * Z n ω)) P := by
    refine hi.mono' (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.mul hmn)).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, Real.abs_exp] using hle
  refine ⟨hj, (integral_mono_ae hj hi hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hn.2 (Real.exp_pos _).le

theorem of_pair {T : ℕ → Ω → ℝ} (hy : BoundedExpMoment P Y p)
    (hz : BoundedExpMoment P Z p)
    (hm : ∀ᶠ n in atTop, AEMeasurable (T n) P)
    (hT : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, T n ω ≤ Y n ω + Z n ω) :
    BoundedExpMoment P T (p / 2) := by
  obtain ⟨M, hM, h₁⟩ := hy.bound
  obtain ⟨N, hN, h₂⟩ := hz.bound
  refine ⟨half_pos hy.pos, M + N, by positivity, ?_⟩
  filter_upwards [h₁, h₂, hm, hT] with n hY hZ hmn he
  have hle : ∀ᵐ ω ∂P, Real.exp (p / 2 * T n ω) ≤
      Real.exp (p * Y n ω) + Real.exp (p * Z n ω) := by
    filter_upwards [he] with ω hω
    have hp := hy.pos
    rcases le_total (Y n ω) (Z n ω) with h | h
    · refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
      rw [Real.exp_le_exp]
      nlinarith
    · refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
      rw [Real.exp_le_exp]
      nlinarith
  have hi := hY.1.add hZ.1
  have hj : Integrable (fun ω => Real.exp (p / 2 * T n ω)) P := by
    refine hi.mono' (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.mul hmn)).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, Real.abs_exp, Pi.add_apply] using hle
  refine ⟨hj, (integral_mono_ae hj hi hle).trans ?_⟩
  simp only [Pi.add_apply, integral_add hY.1 hZ.1]
  exact add_le_add hY.2 hZ.2


theorem tail [IsProbabilityMeasure P] (h : BoundedExpMoment P Y p) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ,
      P {ω | t ≤ Y n ω} ≤ ENNReal.ofReal (M / Real.exp (p * t)) := by
  obtain ⟨M, hM, ht⟩ := h.bound
  refine ⟨M, hM, ?_⟩
  filter_upwards [ht] with n hn
  intro t
  have he := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    hn.1 (Real.exp (p * t))
  simp only [Real.exp_le_exp, mul_le_mul_iff_right₀ h.pos] at he
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity),
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact he.trans hn.2

theorem first (h : BoundedExpMoment P Y p)
    (hm : ∀ᶠ n in atTop, AEMeasurable (Y n) P)
    (hy : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 ≤ Y n ω) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, Integrable (Y n) P ∧ (∫ ω, Y n ω ∂P) ≤ M := by
  have hp := h.pos
  obtain ⟨M, hM, ht⟩ := h.bound
  refine ⟨M / p, by positivity, ?_⟩
  filter_upwards [ht, hm, hy] with n hn hmn h₀
  have hl (ω : Ω) : Y n ω ≤ Real.exp (p * Y n ω) / p := by
    rw [le_div_iff₀ hp, mul_comm]
    linarith [Real.add_one_le_exp (p * Y n ω)]
  have hi := hn.1.div_const p
  have hj : Integrable (Y n) P := by
    refine hi.mono' hmn.aestronglyMeasurable ?_
    filter_upwards [h₀] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω]
    exact hl ω
  refine ⟨hj, (integral_mono hj hi hl).trans ?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right hn.2 hp.le

end BoundedExpMoment
end Rati.SLT
