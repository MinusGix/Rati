/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalObservable

/-! # A uniform normal approximation for dominated posterior reports

Scale out the score dependence of the Gaussian envelope. A single
error bound applies to any measurable test dominated by an observable,
even if the test is chosen after seeing the data.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Filter
open scoped Topology
open ProbabilityTheory

namespace Observable

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {g f : ℝ → ℝ} {z : ℝ}

def size (g : ℝ → ℝ) := ∫ u, |g u| * testWeight 0 u

def stretch (z : ℝ) := Real.exp (z ^ 2 / curvature)

theorem size_nonneg (g : ℝ → ℝ) : 0 ≤ size g :=
  integral_nonneg fun u => mul_nonneg (abs_nonneg _) (testWeight_pos 0 u).le

theorem stretch_one (z : ℝ) : 1 ≤ stretch z :=
  Real.one_le_exp_iff.mpr (div_nonneg (sq_nonneg _) curvature_pos.le)

theorem size_eq (g : ℝ → ℝ) (z : ℝ) :
    (∫ u, |g u| * testWeight |z| u) = size g * stretch z := by
  rw [size, ← integral_mul_const]
  congr 1
  funext u
  simp only [testWeight, LogScale.envelope, stretch, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Real.exp_zero, one_mul,
    show 2 * (curvature / 2) = curvature by ring]
  ring

theorem one : Observable 1 := by
  refine ⟨measurable_const, fun M => ?_⟩
  simpa only [Pi.one_apply, abs_one, pow_zero] using testWeight_integrable M 0

theorem square : Observable (fun x => x ^ 2) := by
  refine ⟨by fun_prop, fun M => ?_⟩
  simpa only [abs_pow, sq_abs] using testWeight_integrable M 2

theorem dominated (hg : Observable g) (hf : Measurable f) (h : ∀ u, |f u| ≤ |g u|) :
    Observable f := by
  refine ⟨hf, fun M => (hg.integrable M).mono' (hf.abs.mul
    (continuous_testWeight M).measurable).aestronglyMeasurable (ae_of_all _ fun u => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (testWeight_pos _ _).le)]
  exact mul_le_mul_of_nonneg_right (h u) (testWeight_pos _ _).le

theorem size_mono (hg : Observable g) (hf : Measurable f) (h : ∀ u, |f u| ≤ |g u|) :
    size f ≤ size g :=
  integral_mono ((hg.dominated hf h).integrable 0) (hg.integrable 0) fun u =>
    mul_le_mul_of_nonneg_right (h u) (testWeight_pos _ _).le

theorem normal_le (hg : Observable g) (z : ℝ) :
    |∫ u, g u ∂gaussianReal z 1| ≤ size g * stretch z := by
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _) (normal_floor z)) ?_
  rw [← abs_of_pos (mass_pos z), ← abs_mul, ← kernel_integral_eq, ← size_eq, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hg.integrable |z|) (ae_of_all _ (kernel_dom le_rfl))

theorem evidence_error (hd : ∀ i, |d i| ≤ 1) (ht : 2 ≤ strength d) (z : ℝ) :
    |evidence d z - mass z| ≤ size 1 * stretch z / time d := by
  have h := one.moment_error hd ht (le_refl |z|)
  rw [size_eq] at h
  simpa only [evidence, Pi.one_apply, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
    using h

def coeff (g : ℝ → ℝ) := 2 * (1 + size 1) * size g

theorem ratio_error {t u v : ℝ} (hg : Observable g) (hf : Measurable f)
    (h : ∀ u, |f u| ≤ |g u|) (ht' : 0 < t) (hm : size 1 * stretch z / t ≤ 1 / 2)
    (he : |v - mass z| ≤ size 1 * stretch z / t)
    (hb : |u - mass z * ∫ x, f x ∂gaussianReal z 1| ≤ size f * stretch z / t) :
    |u / v - ∫ x, f x ∂gaussianReal z 1| ≤ coeff g * stretch z ^ 2 / t := by
  let y := ∫ u, f u ∂gaussianReal z 1
  have hp : 1 / 2 ≤ v := by
    linarith only [(abs_le.mp he).1, hm, normal_floor z]
  have hq : 0 < v := lt_of_lt_of_le (by norm_num) hp
  have hv := hg.dominated hf h
  have hz := stretch_one z
  have hs := mul_le_mul_of_nonneg_right (hg.size_mono hf h) (zero_le_one.trans hz)
  have hy : |y| ≤ size g * stretch z := (hv.normal_le z).trans hs
  have hl := size_nonneg g
  have hk := size_nonneg 1
  have hx : size f * stretch z ≤ size g * stretch z ^ 2 := by
    rw [sq, ← mul_assoc]
    exact hs.trans (le_mul_of_one_le_right (mul_nonneg hl (zero_le_one.trans hz)) hz)
  change |u / v - y| ≤ _
  rw [div_sub' hq.ne', abs_div, abs_of_pos hq, div_le_iff₀ hq]
  have ha : u - v * y =
      (u - mass z * y) + (v - mass z) * -y := by ring
  rw [ha]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, coeff]
  have h₁ := hb.trans (div_le_div_of_nonneg_right hx ht'.le)
  have h₂ := mul_le_mul he hy (abs_nonneg y) (le_trans (abs_nonneg _) he)
  exact (add_le_add h₁ h₂).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hp (by positivity)))

theorem report_error (hg : Observable g) (hf : Measurable f) (h : ∀ u, |f u| ≤ |g u|)
    (hd : ∀ i, |d i| ≤ 1) (ht : 2 ≤ strength d) (hm : size 1 * stretch z / time d ≤ 1 / 2) :
    |report d z f - ∫ u, f u ∂gaussianReal z 1| ≤ coeff g * stretch z ^ 2 / time d := by
  apply ratio_error hg hf h (time_pos d) hm (evidence_error hd ht z)
  rw [← size_eq]
  exact (hg.dominated hf h).moment_error hd ht (le_refl |z|)

end Observable
end Rati.SLT.DiscountProbe.Local
