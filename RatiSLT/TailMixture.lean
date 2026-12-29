/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorRadius
import RatiSLT.PosteriorDomination

/-! # Reward tails as a mixture over signals

Multiplication by the reward magnitude cancels the reciprocal factor
from the uniform amplitude. After discarding small magnitudes, the
resulting posterior is a mixture of *ordinary* prior tails. This is
an exact identity at every record. No smoothness or absence of atoms
of the reward prior is needed.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {a b c x y u l r t ε : ℝ}
  {L : ℕ → ℝ → ℝ} {n : ℕ}

namespace Tail

def mass (μ : Measure ℝ) (a : ℝ) := (μ.restrict unitInterval).real (outside a)

def value (μ : Measure ℝ) (a : ℝ) (g : ℝ → ℝ) :=
  ∫ x in outside a, g x ∂μ.restrict unitInterval

def mean (μ : Measure ℝ) (a : ℝ) (g : ℝ → ℝ) := value μ a g / mass μ a

/-- Remove small rewards and compensate for the change of variables
from amplitude to signal. -/
def density (a : ℝ) (F : ℝ → ℝ) :=
  (outside a).indicator (fun x => |x| * slice F x)

theorem mass_pos [IsFiniteMeasure μ] (hμ : μ unitInterval ≠ 0) :
    0 < mass μ a ↔ a < priorRadius μ := by
  rw [mass, measureReal_def, Measure.restrict_apply (outside_measurable _), lt_priorRadius hμ]
  exact ⟨fun h he => by simp [he] at h, fun h =>
    ENNReal.toReal_pos h (measure_ne_top _ _)⟩

theorem value_one (μ : Measure ℝ) (a : ℝ) : value μ a (fun _ => 1) = mass μ a := by
  rw [value, setIntegral_const, smul_eq_mul, mul_one, mass]

private def kernel (a : ℝ) (g F : ℝ → ℝ) (x v : ℝ) :=
  if max a |v| < |x| then g x * F v else 0

private theorem kernel_integrable (a : ℝ) (hg : IntegrableOn g unitInterval μ)
    (hF : Continuous F) : Integrable (Function.uncurry (kernel a g F))
      ((μ.restrict unitInterval).prod (volume.restrict unitInterval)) := by
  have hm : MeasurableSet {z : ℝ × ℝ | max a |z.2| < |z.1|} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact (hg.mul_prod hF.integrableOn_Icc).indicator hm

private theorem left (a : ℝ) (g F : ℝ → ℝ) (hx : x ∈ unitInterval) :
    (∫ v in unitInterval, kernel a g F x v) = g x * density a F x := by
  by_cases ha : a < |x|
  · have he : kernel a g F x = (Ioo (-|x|) |x|).indicator (fun v => g x * F v) := by
      ext v
      simp only [kernel, indicator, max_lt_iff, ha, true_and, mem_Ioo, abs_lt]
    have hl := abs_le.mpr (show -1 ≤ x ∧ x ≤ 1 from hx)
    have hs : Ioo (-|x|) |x| ⊆ unitInterval :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc (neg_le_neg hl) hl)
    rw [density, indicator_of_mem (show x ∈ outside a from ha), he,
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hs,
      integral_const_mul, ← integral_Icc_eq_integral_Ioo, slice_interval_mass]
  simp only [kernel, max_lt_iff, ha, false_and, ite_false, integral_zero, density,
    indicator_of_notMem (show x ∉ outside a from ha), mul_zero]

private theorem right (μ : Measure ℝ) (a : ℝ) (g F : ℝ → ℝ) (v : ℝ) :
    (∫ x in unitInterval, kernel a g F x v ∂μ) = value μ (max a |v|) g * F v := by
  have he : (fun x => kernel a g F x v) =
      (outside (max a |v|)).indicator (fun x => g x * F v) := by
    ext x
    simp [kernel, indicator, outside]
  rw [he, integral_indicator (outside_measurable _), integral_mul_const, value]

variable [IsFiniteMeasure μ]

theorem integrable_value (a : ℝ) (hg : IntegrableOn g unitInterval μ) (hF : Continuous F) :
    IntegrableOn (fun v => value μ (max a |v|) g * F v) unitInterval := by
  simp_rw [← right]
  exact (kernel_integrable a hg hF).integral_prod_right

theorem mixture (a : ℝ) (hg : IntegrableOn g unitInterval μ) (hF : Continuous F) :
    (∫ x in unitInterval, g x * density a F x ∂μ) =
      ∫ v in unitInterval, value μ (max a |v|) g * F v := by
  rw [← show (∫ x in unitInterval, ∫ v in unitInterval, kernel a g F x v ∂volume ∂μ) =
    ∫ x in unitInterval, g x * density a F x ∂μ from
      integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun _ hx => left a g F hx),
    integral_integral_swap (kernel_integrable a hg hF)]
  exact integral_congr_ae (ae_of_all _ (right μ a g F))

theorem normalizer (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) (hF : Continuous F) :
    (∫ x in unitInterval, density a F x ∂μ) = ∫ v in unitInterval, mass μ (max a |v|) * F v := by
  simpa only [one_mul, value_one] using mixture a (μ := μ) (integrable_const 1) hF

theorem weighted_bounds (hμ : μ unitInterval ≠ 0)
    (hb : ∀ t ∈ Ico a (priorRadius μ), mean μ t g ∈ Icc l u) (ht : a ≤ t) :
    value μ t g ∈ Icc (l * mass μ t) (u * mass μ t) := by
  rcases lt_or_ge t (priorRadius μ) with hh | hh
  · have hp := (mass_pos hμ).mpr hh
    exact ⟨(le_div_iff₀ hp).mp (hb t ⟨ht, hh⟩).1, (div_le_iff₀ hp).mp (hb t ⟨ht, hh⟩).2⟩
  have hn : μ.restrict unitInterval (outside t) = 0 := by
    rw [Measure.restrict_apply (outside_measurable _)]
    exact not_ne_iff.mp fun he => hh.not_gt ((lt_priorRadius hμ).mpr he)
  simp [value, mass, Measure.restrict_eq_zero.mpr hn, measureReal_def, hn]

/-- A finite-sample transfer of a simultaneous bound on all prior
tails above one cutoff. -/
theorem bounds (hμ : μ unitInterval ≠ 0) (hg : IntegrableOn g unitInterval μ)
    (hF : Continuous F) (hp : ∀ x, 0 ≤ F x) (hd : 0 < ∫ x in unitInterval, density a F x ∂μ)
    (hb : ∀ t ∈ Ico a (priorRadius μ), mean μ t g ∈ Icc l u) :
    posteriorMean μ unitInterval g (density a F) ∈ Icc l u := by
  have hi : IntegrableOn (fun v => mass μ (max a |v|) * F v) unitInterval := by
    simpa only [value_one] using integrable_value a (μ := μ) (integrable_const 1) hF
  have hj := integrable_value a hg hF
  rw [posteriorMean, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd,
    mixture a hg hF, normalizer μ a hF, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono (hi.const_mul l) hj fun v => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weighted_bounds hμ hb (le_max_left _ _)).1 (hp _)
  refine integral_mono hj (hi.const_mul u) fun v => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weighted_bounds hμ hb (le_max_left _ _)).2 (hp _)

end Tail
end Rati.SLT.ProductModel
