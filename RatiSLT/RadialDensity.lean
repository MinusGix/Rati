/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SliceWeight

/-! # A latent reward slice is a direct posterior probability

With a uniform amplitude, a proposed reward x can realize exactly
the interval from −|x| to |x|. Its marginal likelihood, divided by
the full signal mass, is the direct probability of this interval
divided by |x|. Density bounds control the apparent singularity at zero.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
  {L K : ℕ → ℝ → ℝ} {n : ℕ}
variable {r p q : ℝ}

def directDensity (F : ℝ → ℝ) (v : ℝ) := F v / (2 * direct F 1)

def radial (F : ℝ → ℝ) (r : ℝ) :=
  posteriorMean volume unitInterval ((Icc (-r) r).indicator 1) F

theorem twice_direct (F : ℝ → ℝ) : 2 * direct F 1 = ∫ v in unitInterval, F v := by
  simp only [direct, Pi.one_apply, one_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem slice_density (F : ℝ → ℝ) : slice (directDensity F) = sliceWeight F := by
  ext x
  rw [slice, sliceWeight, slice, ← div_eq_inv_mul]
  simp only [directDensity, integral_div]

theorem radial_eq (F : ℝ → ℝ) (hr : r ≤ 1) :
    radial F r = (∫ x in Icc (-r) r, F x) / (2 * direct F 1) := by
  have he (v) : (Icc (-r) r).indicator (1 : ℝ → ℝ) v * F v = (Icc (-r) r).indicator F v := by
    by_cases h : v ∈ Icc (-r) r <;> simp [h]
  simp only [radial, posteriorMean, he, setIntegral_indicator measurableSet_Icc, twice_direct,
    inter_eq_right.mpr (show Icc (-r) r ⊆ unitInterval from Icc_subset_Icc (neg_le_neg hr) hr)]

theorem radial_slice (F : ℝ → ℝ) (hx : x ∈ unitInterval) :
    radial F |x| = |x| * sliceWeight F x := by
  have he : slice F |x| = slice F x := by
    rcases le_total x 0 with hh | hh
    · rw [abs_of_nonpos hh, slice_even]
    rw [abs_of_nonneg hh]
  rw [radial_eq F (abs_le.mpr hx), ← slice_eq F (abs_nonneg x), he, sliceWeight,
    ← div_eq_inv_mul, mul_div_assoc]

theorem sliceWeight_radial (F : ℝ → ℝ) (hx : x ∈ unitInterval) (hn : x ≠ 0) :
    sliceWeight F x = reciprocalWeight x * radial F |x| := by
  rw [radial_slice F hx, reciprocalWeight, inv_mul_cancel_left₀ (abs_ne_zero.mpr hn)]

theorem radial_mem (hc : Continuous F) (hp : ∀ v, 0 < F v) (hr : r ∈ Icc (0 : ℝ) 1) :
    radial F r ∈ Icc (0 : ℝ) 1 := by
  have hx : r ∈ unitInterval := abs_le.mp (by simpa only [abs_of_nonneg hr.1] using hr.2)
  rw [← abs_of_nonneg hr.1, radial_slice F hx]
  have hh := sliceWeight_pos hc hp r
  refine ⟨mul_nonneg (abs_nonneg _) hh.le, ?_⟩
  rcases eq_or_ne r 0 with rfl | hn
  · simp
  refine (mul_le_mul_of_nonneg_left (sliceWeight_bounds hc hp hx hn).2 (abs_nonneg _)).trans_eq ?_
  rw [reciprocalWeight, mul_inv_cancel₀ (abs_ne_zero.mpr hn)]

theorem sliceWeight_small (hc : Continuous F) (hx : |x| ≤ r)
    (hh : ∀ v, |v| ≤ r → directDensity F v ≤ c) : sliceWeight F x ≤ 2 * c := by
  have hi : Continuous (fun y => directDensity F (x * y)) :=
    (hc.comp (continuous_const.mul continuous_id')).div_const _
  rw [← slice_density, slice]
  refine (setIntegral_mono_on hi.integrableOn_Icc continuous_const.integrableOn_Icc
    measurableSet_Icc (g := fun _ => c) ?_).trans_eq ?_
  · intro y hy
    apply hh
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hy)).trans hx
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
  norm_num

end Rati.SLT.ProductModel
