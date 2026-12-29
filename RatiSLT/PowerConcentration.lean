/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DirectConcentration

/-! # Concentration after weighting by a vanishing reward function

If consecutive even moments have vanishing ratio, the same posterior
weighted by the lower power still concentrates at zero. This gives a
local evaluation rule for higher-order terms.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
variable {L : ℕ → ℝ → ℝ}
variable {m : ℕ} {v : ℝ → ℝ}

def evenWeight (m : ℕ) (x : ℝ) := x ^ (2 * m)

def evenMean (F : ℝ → ℝ) (m : ℕ) := directMean F (evenWeight m)

def MomentRatio (L : ℕ → ℝ → ℝ) (m : ℕ) :=
  Tendsto (fun n => evenMean (L n) (m + 1) / evenMean (L n) m) atTop (𝓝 0)

theorem evenWeight_nonneg (m : ℕ) (x : ℝ) : 0 ≤ evenWeight m x := by
  rw [evenWeight, pow_mul]
  positivity

theorem evenMean_pos (hF : Continuous F) (hp : ∀ x, 0 < F x) (m : ℕ) : 0 < evenMean F m := by
  refine div_pos (div_pos ?_ zero_lt_two) (direct_pos hF hp)
  exact unit_integral_pos (g := fun x => evenWeight m x * F x)
    (by unfold evenWeight; fun_prop)
    (fun x => mul_nonneg (evenWeight_nonneg _ _) (hp x).le)
    (fun x hx => mul_pos (pow_pos hx _) (hp x))

theorem weighted_approximation (hF : Continuous F) (hp : ∀ x, 0 < F x)
    (hw : Continuous w) (hn : ∀ x ∈ unitInterval, 0 ≤ w x) (hg : Continuous g)
    (he : ∀ x ∈ unitInterval, |g x - g 0| ≤ a + b * x ^ 2) :
    |directMean F (fun x => w x * g x) - g 0 * directMean F w| ≤
      a * directMean F w + b * directMean F (fun x => x ^ 2 * w x) := by
  let f := fun x => w x * g x - g 0 * w x
  have hu : Continuous (fun x => w x * g x) := hw.mul hg
  have hv : Continuous (fun x => g 0 * w x) := continuous_const.mul hw
  have hs : Continuous (fun x => a * w x) := by fun_prop
  have ht : Continuous (fun x => b * (x ^ 2 * w x)) := by fun_prop
  have hf : Continuous f := hu.sub hv
  have hh : |directMean F f| ≤ directMean F (fun x => a * w x + b * (x ^ 2 * w x)) := by
    refine (directMean_abs hF hp f).trans (directMean_mono hF hp hf.abs (hs.add ht)
      fun x hx => ?_)
    rw [show f x = (g x - g 0) * w x by unfold f; ring, abs_mul, abs_of_nonneg (hn _ hx)]
    exact (mul_le_mul_of_nonneg_right (he _ hx) (hn _ hx)).trans_eq (by ring)
  unfold f at hh
  rwa [directMean_sub hF hu hv, directMean_mul _ w, directMean_add hF hs ht,
    directMean_mul _ w, directMean_mul] at hh

theorem continuous_weighted_limit (hc : ∀ n, Continuous (L n)) (hp : ∀ n x, 0 < L n x)
    (hw : Continuous w) (hn : ∀ x ∈ unitInterval, 0 ≤ w x)
    (hm : ∀ᶠ n in atTop, 0 < directMean (L n) w)
    (hr : Tendsto (fun n => directMean (L n) (fun x => x ^ 2 * w x) /
      directMean (L n) w) atTop (𝓝 0)) (hg : Continuous g) :
    Tendsto (fun n => directMean (L n) (fun x => w x * g x) / directMean (L n) w)
      atTop (𝓝 (g 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨C, _, hv⟩ := quadratic_majorant hg (half_pos he)
  have hh := hr.const_mul C
  rw [mul_zero] at hh
  filter_upwards [hm, hh.eventually (gt_mem_nhds (half_pos he))] with n h₁ h₂
  have ht := weighted_approximation (hc n) (hp n) hw hn hg hv
  rw [← mul_div_assoc, div_lt_iff₀ h₁] at h₂
  rw [Real.dist_eq, div_sub' h₁.ne', mul_comm (directMean (L n) w),
    abs_div, abs_of_pos h₁, div_lt_iff₀ h₁]
  linarith only [ht, h₂]

theorem MomentRatio.evaluate (hr : MomentRatio L m) (hc : ∀ n, Continuous (L n))
    (hp : ∀ n x, 0 < L n x) (hg : Continuous g) :
    Tendsto (fun n => directMean (L n) (fun x => x ^ (2 * m) * g x) / evenMean (L n) m)
      atTop (𝓝 (g 0)) := by
  have he : evenWeight (m + 1) = fun x => x ^ 2 * evenWeight m x := by
    ext x
    rw [evenWeight, evenWeight, Nat.mul_add, Nat.mul_one, pow_add, mul_comm]
  unfold MomentRatio evenMean at hr
  rw [he] at hr
  exact continuous_weighted_limit (w := evenWeight m) hc hp (by unfold evenWeight; fun_prop)
    (fun x _ => evenWeight_nonneg m x)
    (Eventually.of_forall fun n => evenMean_pos (hc n) (hp n) m) hr hg

end Rati.SLT.ProductModel
