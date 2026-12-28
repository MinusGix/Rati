/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SymmetricTilt
import Mathlib.Analysis.Complex.ExponentialBounds
import RatiSLTExamples.Miscalibration

/-!
# Decision ordering at the second critical exponent

Under matched calibration the product model assigns *more* cost than
the direct model on nonzero interior signals. Under the finite tilt
the product model assigns *less*. The latent amplitude averages the
direct posterior over tilts smaller in magnitude.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

open MeasureTheory Set ProbeRates SymmetricTilt Filter
open scoped Topology

private abbrev U := Icc (-1 : ℝ) 1

theorem directTilt_eq (z : ℝ) : directTilt z = second z := by
  unfold directTilt tilt posteriorMean
  rw [box_integral_coord (fun x => x ^ 2 * Real.exp (z * x)),
    box_integral_coord (fun x => Real.exp (z * x)),
    mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

private theorem swap (H : ℝ → ℝ → ℝ) (h : Continuous (Function.uncurry H)) :
    (∫ w in box, H (w 0) (w 1)) = ∫ y in U, ∫ x in U, H x y := by
  have hi : IntegrableOn (Function.uncurry H) (U ×ˢ U) (volume.prod volume) :=
    h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi
  exact (box_integrals H h).1.trans (integral_integral_swap hi)

/-- Integrate the tilted reward and mass separately over the bias.
Averaging posterior means without their evidence weights would give a
different answer. -/
theorem latentTilt_eq (z : ℝ) :
    latentTilt z = (∫ y in U, moment (z * y)) / (∫ y in U, SymmetricTilt.mass (z * y)) := by
  unfold latentTilt tilt posteriorMean
  rw [swap (fun x y => x ^ 2 * Real.exp (z * (x * y))) (by unfold Function.uncurry; fun_prop),
    swap (fun x y => Real.exp (z * (x * y))) (by unfold Function.uncurry; fun_prop)]
  simp_rw [show ∀ x y : ℝ, z * (x * y) = z * y * x from fun x y => by ring]
  rfl

theorem tilt_order {z : ℝ} (hz : z ≠ 0) :
    1 / 3 < latentTilt z ∧ latentTilt z < directTilt z ∧ directTilt z < 1 := by
  have hzero : second 0 = 1 / 3 := by
    rw [← directTilt_eq, directTilt, tilt_zero, square_prior_mean]
  have hm : Continuous fun y => SymmetricTilt.mass (z * y) :=
    continuous_mass.comp (by fun_prop : Continuous fun y : ℝ => z * y)
  have hq : Continuous fun y => moment (z * y) :=
    continuous_moment.comp (by fun_prop : Continuous fun y : ℝ => z * y)
  have hp : 0 < ∫ y in U, SymmetricTilt.mass (z * y) := by
    simpa only [integral_zero] using integral_strict (continuous_const (y := (0 : ℝ))) hm
      (fun _ _ => (mass_pos _).le) ⟨0, by norm_num [U], mass_pos _⟩
  have h₀ : second 0 < second z := second_strict (by rw [abs_zero]; exact abs_pos.mpr hz)
  rw [latentTilt_eq, directTilt_eq, ← hzero, lt_div_iff₀ hp, div_lt_iff₀ hp,
    ← integral_const_mul, ← integral_const_mul]
  refine ⟨integral_strict (continuous_const.mul hm) hq ?_ ⟨1, by norm_num [U], ?_⟩,
    integral_strict hq (continuous_const.mul hm) ?_ ⟨0, by norm_num [U], ?_⟩,
    second_lt_one _⟩
  · intro y _
    rw [← le_div_iff₀ (mass_pos _)]
    by_cases hy : z * y = 0
    · rw [hy]; exact le_rfl
    · exact (second_strict (by rw [abs_zero]; exact abs_pos.mpr hy)).le
  · rw [mul_one, ← lt_div_iff₀ (mass_pos _)]
    exact h₀
  · intro y hy
    rw [← div_le_iff₀ (mass_pos _)]
    apply second_mono
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hy)
  · rw [mul_zero, ← div_lt_iff₀ (mass_pos _)]
    exact h₀

theorem half_bounds : directTilt (1 / 2) < 1 / 2 ∧ 1 / 2 < ProductDecision.cost (1 / 2) := by
  constructor
  · have hu : Real.cosh 1 < 2 := by
      rw [Real.cosh_eq]
      have hl : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith only [hl, Real.exp_one_lt_three]
    have h : Real.cosh (1 / 2) < 3 / 2 := by
      have he := Real.cosh_two_mul (1 / 2)
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at he
      nlinarith only [hu, he, Real.cosh_sq_sub_sinh_sq (1 / 2)]
    rw [directTilt_eq]
    refine (second_bound _).trans_lt ?_
    rw [← directTilt_eq, directTilt, tilt_zero, square_prior_mean]
    linarith only [h]
  · rw [ProductDecision.cost_eq (by norm_num : (1 : ℝ) / 2 ≠ 0) (by norm_num),
      abs_of_pos (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [lt_div_iff₀ (by linarith)]
    linarith only [Real.log_two_lt_d9]

/-- Same true signal, same record, same safe alternative. When the
assumed exponent moves from the true value to the finite-tilt boundary,
both recommendations reverse with probability tending to one. -/
theorem reversal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (ha : 0 < α) (ha' : α < 1 / 2)
    {X : ∀ n, Fin n → Ω → Bool} (hX : ∀ n, IsProbeSample P (assumed α n) (1 / 2) (X n)) :
    ∃ c, 1 / 3 < c ∧ c < 1 / 2 ∧
      Tendsto (fun n => P.real {ω | ¬ (
        (direct (assumed α n) (fun i => X n i ω) < c ∧
          c < latent (assumed α n) (fun i => X n i ω)) ∧
        (latent (assumed (1 - α) n) (fun i => X n i ω) < c ∧
          c < direct (assumed (1 - α) n) (fun i => X n i ω)))}) atTop (𝓝 0) := by
  obtain ⟨hl, hm, _⟩ := tilt_order (by norm_num : (1 : ℝ) / 2 ≠ 0)
  obtain ⟨c, h₁, h₂⟩ := exists_between hm
  have hc := hl.trans h₁
  have hd := h₂.trans half_bounds.1
  obtain ⟨d, l⟩ := (matched ha.le ha' (by norm_num : |(1 : ℝ) / 2| ≤ 1)).in_probability hX
  obtain ⟨d', l'⟩ := (critical ha ha' (β := 1 - α) (by ring) _).in_probability hX
  have ht := (opposite_actions d l (by linarith only [hc] : ((1 : ℝ) / 2) ^ 2 < c)
    (hd.trans half_bounds.2)).add (opposite_actions l' d' h₁ h₂)
  rw [zero_add] at ht
  refine ⟨c, hc, hd, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) fun n => ?_⟩
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  exact fun _ h => not_and_or.mp h

end Rati.SLT.DiscountProbe.Calibration
