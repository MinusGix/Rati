/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalIntegral
import RatiSLT.ProductModel

/-! # Direct evidence in local coordinates -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u : ℝ}
variable {g : ℝ → ℝ}

def mass (z : ℝ) := Real.sqrt (2 * Real.pi) * Real.exp (z ^ 2 / 2)
def moment (d : ι → ℝ) (z : ℝ) (g : ℝ → ℝ) := ∫ u, g u * weight d z u
def evidence (d : ι → ℝ) (z : ℝ) := moment d z 1
def report (d : ι → ℝ) (z : ℝ) (g : ℝ → ℝ) := moment d z g / evidence d z

theorem mass_pos (z : ℝ) : 0 < mass z := by unfold mass; positivity

theorem continuous_mass : Continuous mass := by unfold mass; fun_prop

theorem kernel_eq (z u : ℝ) : LogScale.kernel z u = mass z * gaussianPDFReal z 1 u := by
  rw [LogScale.kernel, mass, gaussianPDFReal, NNReal.coe_one, mul_one, mul_one,
    mul_mul_mul_comm, mul_inv_cancel₀ (by positivity), one_mul, ← Real.exp_add]
  congr 1
  ring

theorem kernel_integral_eq (z : ℝ) (g : ℝ → ℝ) :
    (∫ u, g u * LogScale.kernel z u) = mass z * ∫ u, g u ∂gaussianReal z 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [kernel_eq, smul_eq_mul]
  ring

theorem moment_bound (hd : ∀ i, |d i| ≤ 1) (ht : 2 ≤ strength d)
    (hz : |z| ≤ M) (hg : Measurable g) (hb : ∀ u, |g u| ≤ 1 + u ^ 2) :
    |moment d z g - mass z * ∫ u, g u ∂gaussianReal z 1| ≤ errorConstant M / time d := by
  rw [← kernel_integral_eq]
  exact integrated_error hd ht hz hg hb

theorem evidence_bound (hd : ∀ i, |d i| ≤ 1) (ht : 2 ≤ strength d) (hz : |z| ≤ M) :
    |evidence d z - mass z| ≤ errorConstant M / time d := by
  have he := moment_bound (g := 1) hd ht hz measurable_const
    (fun u => by simp [sq_nonneg])
  simpa only [evidence, Pi.one_apply, integral_const, probReal_univ, one_smul, mul_one] using he

theorem normal_second (z : ℝ) : (∫ u, u ^ 2 ∂gaussianReal z 1) = 1 + z ^ 2 := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := z) (v := 1) 2 (by simp))
  simp only [variance_id_gaussianReal, NNReal.coe_one, Pi.pow_apply, id_eq,
    integral_id_gaussianReal] at h
  exact (eq_sub_iff_add_eq.mp h).symm

/-- Likelihood in coordinates u = r x, with arbitrary scale r. -/
def weightAtScale (d : ι → ℝ) (r z : ℝ) : ℝ → ℝ :=
  {u | |u| ≤ r}.indicator (fun u => Real.exp (z * u - divergence d 0 (u / r)))

def momentAtScale (d : ι → ℝ) (r z : ℝ) (g : ℝ → ℝ) :=
  ∫ u, g u * weightAtScale d r z u

theorem scaled_moment_eq (d : ι → ℝ) (a : ι → Bool) (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    momentAtScale d r (score d 0 a / r) g = 2 * r / likelihood d a 0 *
      ProductModel.direct (likelihood d a) (fun x => g (r * x)) := by
  let f (x : ℝ) := g (r * x) * likelihood d a x
  have hp := likelihood_pos d a 0
  have he (u : ℝ) : g u * weightAtScale d r (score d 0 a / r) u =
      ProductModel.unitInterval.indicator f (r⁻¹ * u) / likelihood d a 0 := by
    have hv : r⁻¹ * u ∈ ProductModel.unitInterval ↔ |u| ≤ r := by
      rw [ProductModel.unitInterval, mem_Icc, ← abs_le, ← div_eq_inv_mul, abs_div,
        abs_of_pos hr, div_le_one hr]
    by_cases hu : |u| ≤ r
    · rw [Set.indicator_of_mem (hv.mpr hu), weightAtScale, Set.indicator_of_mem hu]
      unfold f
      rw [mul_inv_cancel_left₀ hr.ne', mul_div_assoc, likelihood_ratio,
        sub_zero, ← div_eq_inv_mul, div_mul_eq_mul_div, mul_div_assoc]
    · rw [Set.indicator_of_notMem (mt hv.mp hu), weightAtScale, Set.indicator_of_notMem hu,
        mul_zero, zero_div]
  unfold momentAtScale
  simp_rw [he]
  rw [integral_div, Measure.integral_comp_inv_mul_left, integral_indicator measurableSet_Icc,
    abs_of_pos hr, smul_eq_mul, ProductModel.direct]
  unfold f
  field_simp

theorem moment_eq (d : ι → ℝ) (a : ι → Bool) (g : ℝ → ℝ) :
    moment d (tilt d a) g = 2 * root d / likelihood d a 0 *
      ProductModel.direct (likelihood d a) (fun x => g (root d * x)) :=
  scaled_moment_eq d a g (root_pos d)

end Rati.SLT.DiscountProbe.Local
