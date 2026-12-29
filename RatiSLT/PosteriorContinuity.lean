/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FiberIntegral

/-! # From a vanishing second moment to continuous observables

A distribution concentrating at zero integrates every fixed continuous
function on the reward interval asymptotically at its value at zero.
This applies separately to the direct and latent posteriors.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
variable {L : ℕ → ℝ → ℝ} {ε : ℝ}

theorem directMean_const (hF : Continuous F) (hp : ∀ x, 0 < F x) (c : ℝ) :
    directMean F (fun _ => c) = c := by
  have hf := direct_pos hF hp
  rw [directMean, div_eq_iff hf.ne']
  simp only [direct, integral_const_mul, Pi.one_apply, one_mul, mul_div_assoc]

theorem directMean_mul (F g : ℝ → ℝ) (c : ℝ) :
    directMean F (fun x => c * g x) = c * directMean F g := by
  simp only [directMean, direct, mul_assoc, integral_const_mul, mul_div_assoc]

theorem directMean_add (hF : Continuous F) (hg : Continuous g) (hh : Continuous h) :
    directMean F (fun x => g x + h x) = directMean F g + directMean F h := by
  have hu : Continuous (fun x => g x * F x) := hg.mul hF
  have hv : Continuous (fun x => h x * F x) := hh.mul hF
  simp only [directMean, direct, add_mul,
    integral_add hu.integrableOn_Icc hv.integrableOn_Icc, add_div]

theorem directMean_sub (hF : Continuous F) (hg : Continuous g) (hh : Continuous h) :
    directMean F (fun x => g x - h x) = directMean F g - directMean F h := by
  have hu : Continuous (fun x => g x * F x) := hg.mul hF
  have hv : Continuous (fun x => h x * F x) := hh.mul hF
  simp only [directMean, direct, sub_mul,
    integral_sub hu.integrableOn_Icc hv.integrableOn_Icc, sub_div]

theorem directMean_mono (hF : Continuous F) (hp : ∀ x, 0 < F x)
    (hg : Continuous g) (hh : Continuous h) (he : ∀ x ∈ unitInterval, g x ≤ h x) :
    directMean F g ≤ directMean F h := by
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ zero_le_two)
    (direct_pos hF hp).le
  exact setIntegral_mono_on (hg.mul hF).integrableOn_Icc (hh.mul hF).integrableOn_Icc
    measurableSet_Icc fun x hx => mul_le_mul_of_nonneg_right (he x hx) (hp x).le

theorem directMean_abs (hF : Continuous F) (hp : ∀ x, 0 < F x) (g : ℝ → ℝ) :
    |directMean F g| ≤ directMean F (fun x => |g x|) := by
  rw [directMean, directMean, abs_div, abs_of_pos (direct_pos hF hp)]
  refine div_le_div_of_nonneg_right ?_ (direct_pos hF hp).le
  rw [direct, direct, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (hp _)]

theorem quadratic_majorant (hg : Continuous g) (he : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ unitInterval, |g x - g 0| ≤ ε + C * x ^ 2 := by
  obtain ⟨δ, hd, hu⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) ε he
  have hc : Continuous (fun x => |g x - g 0|) := by fun_prop
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hc.continuousOn
  refine ⟨|g y - g 0| / δ ^ 2, by positivity, fun x hx => ?_⟩
  rcases lt_or_ge |x| δ with hh | hh
  · have hv := hu (x := x) (by simpa only [Real.dist_eq, sub_zero] using hh)
    rw [Real.dist_eq] at hv
    exact hv.le.trans (le_add_of_nonneg_right (by positivity))
  have hl : δ ^ 2 ≤ x ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ hd.le hh 2
  have hh' : |g x - g 0| ≤ |g y - g 0| := hy hx
  refine hh'.trans (le_add_of_nonneg_of_le he.le ?_)
  exact (div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')).symm.le.trans
    (mul_le_mul_of_nonneg_left hl (by positivity))

theorem directMean_limit (hc : ∀ n, Continuous (L n)) (hp : ∀ n x, 0 < L n x)
    (hs : Tendsto (fun n => directCost (L n)) atTop (𝓝 0)) (hg : Continuous g) :
    Tendsto (fun n => directMean (L n) g) atTop (𝓝 (g 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨C, _, hu⟩ := quadratic_majorant hg (half_pos he)
  have hh := hs.const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos he))] with n hn
  have hd : Continuous (fun x : ℝ => C * x ^ 2) := by fun_prop
  have ht := (directMean_abs (hc n) (hp n) (fun x => g x - g 0)).trans
    (directMean_mono (hc n) (hp n) (by fun_prop) (by fun_prop) hu)
  rw [directMean_sub (hc n) hg continuous_const, directMean_const (hc n) (hp n),
    directMean_add (hc n) continuous_const hd, directMean_const (hc n) (hp n),
    directMean_mul] at ht
  rw [Real.dist_eq]
  exact ht.trans_lt (by change ε / 2 + C * directCost (L n) < ε; linarith only [hn])

theorem slice_positive (hF : Continuous F) (hp : ∀ x, 0 < F x) (x : ℝ) :
    0 < slice F x :=
  unit_integral_pos (g := fun y => F (x * y)) (by fun_prop) (fun _ => (hp _).le)
    (fun _ _ => hp _)

theorem latentMean_limit (hc : ∀ n, Continuous (L n)) (hp : ∀ n x, 0 < L n x)
    (hs : Tendsto (fun n => latentCost (L n)) atTop (𝓝 0)) (hg : Continuous g) :
    Tendsto (fun n => latentMean (L n) g) atTop (𝓝 (g 0)) := by
  have he := directMean_limit (fun n => continuous_slice (hc n))
    (fun n => slice_positive (hc n) (hp n)) (by
      simpa only [directCost_eq, latentCost_eq] using hs) hg
  simp only [latentMean_eq]
  exact he

end Rati.SLT.ProductModel
