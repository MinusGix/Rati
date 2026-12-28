/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeDensity

/-! # Alternative density for an atom with arbitrary positive mass

Scale the alternative prior in the denominator only. This keeps the
reference measure for all numerator regions fixed when the atom moves.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}
variable {g : W → ℝ} {a b u j R B r : ℝ}

/-- Alternative prior after normalizing the atom of mass R to one. -/
def relative (μ : Measure W) (R : ℝ) := ENNReal.ofReal R⁻¹ • μ

theorem relative_finite (R : ℝ) (hμ : μ S ≠ ⊤) : relative μ R S ≠ ⊤ := by
  rw [relative, smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ

theorem relative_integral (hR : 0 < R) (S : Set W) (μ : Measure W) (g : W → ℝ) :
    (∫ w in S, g w ∂relative μ R) = (∫ w in S, g w ∂μ) / R := by
  rw [relative, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, div_eq_inv_mul]

/-- The posterior cost on the original scale. The atom is assigned cost zero. -/
def movingCost (μ ν : Measure W) (S : Set W) (R : ℝ) (L : W → ℝ) :=
  (∫ w in S, L w ∂ν) / (R + ∫ w in S, L w ∂μ)

theorem cost_relative (μ ν : Measure W) (S : Set W) (L : W → ℝ) (hR : 0 < R) :
    cost (relative μ R) ν S L = R * movingCost μ ν S R L := by
  rw [cost, movingCost, relative_integral hR, add_div' _ _ _ hR.ne', one_mul, div_div_eq_mul_div]
  ring

theorem cost_relative_self (μ : Measure W) (S : Set W) (L : W → ℝ) (hR : 0 < R) :
    cost (relative μ R) (relative μ R) S L = cost (relative μ R) μ S L / R := by
  rw [cost, cost, relative_integral hR]
  ring

namespace Experiment

variable (e : Experiment P S K t c C p M F D)
include e

theorem moving_mean (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤) (hR : 0 < R) :
    R * (∫ ω, movingCost μ ν S R (F ω) ∂P) =
      ∫ w in S, density P (relative μ R) S F w ∂ν := by
  rw [← e.mean_eq hS (relative_finite _ hμ) hν]
  simp_rw [fun ω => cost_relative μ ν S (F ω) hR, integral_const_mul]

theorem moving_share (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hR : 0 < R) :
    (∫ ω, cost (relative μ R) (relative μ R) S (F ω) ∂P) =
      (∫ w in S, density P (relative μ R) S F w ∂μ) / R := by
  simp_rw [fun ω => cost_relative_self μ S (F ω) hR, integral_div]
  rw [e.mean_eq hS (relative_finite _ hμ) hμ]

omit [IsProbabilityMeasure P] in
theorem kernel_cap (hS : MeasurableSet S) (hR : 0 < R) (μ : Measure W) (ω : Ω) :
    (∫ w in S, kernel (relative μ R) S (F ω) w ∂μ) ≤ R := by
  have hp := setIntegral_nonneg (μ := μ) hS (e.nonneg ω)
  unfold kernel
  rw [integral_div, relative_integral hR, div_le_iff₀ (by positivity),
    mul_add, mul_one, mul_div_cancel₀ _ hR.ne']
  exact le_add_of_nonneg_left hR.le

theorem weighted_cap (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hA : MeasurableSet A)
    (ha : A ⊆ S) (hR : 0 < R) (hg : Measurable g)
    (hB : 0 ≤ B) (hb : ∀ w ∈ A, 0 ≤ g w ∧ g w ≤ B) :
    ∀ᵐ ω ∂P, (∫ w in A, kernel (relative μ R) S (F ω) w ∂weightedPrior μ g) ≤ B * R := by
  let ρ := relative μ R
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  filter_upwards [(e.kernel_prod hS (relative_finite R hμ) hS Subset.rfl hμ).prod_right_ae]
    with ω hi
  have hj : IntegrableOn (kernel ρ S (F ω)) S μ := hi
  have hu : (∫ w in A, kernel ρ S (F ω) w ∂μ) ≤ R := by
    exact (setIntegral_mono_set hj ((ae_restrict_mem hS).mono
      (fun w hw => (e.kernel_mem hS ρ ω hw).1)) (ae_of_all _ fun _ => @ha _)).trans
      (e.kernel_cap hS hR μ ω)
  rw [weightedPrior, setIntegral_withDensity_eq_setIntegral_toReal_smul hg.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hA]
  refine (integral_mono_of_nonneg ?_ ((hj.mono_set ha).const_mul B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hA] with w hw
    exact mul_nonneg ENNReal.toReal_nonneg (e.kernel_mem hS ρ ω (ha hw)).1
  · filter_upwards [ae_restrict_mem hA] with w hw
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hb w hw).1]
    exact mul_le_mul_of_nonneg_right (hb w hw).2 (e.kernel_mem hS ρ ω (ha hw)).1
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hu hB

end Experiment
end Rati.SLT.Spike
