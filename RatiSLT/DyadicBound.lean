/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RescaledVolumes

/-! # Bounding a tail by successive differences

Suppose the tail tends to zero, its drop over a doubling is
at most a multiple of a scale g, and g(2t) / g(t) tends to a
number smaller than one. The same scale bounds the tail.
-/

noncomputable section
namespace Rati.SLT.ConfidenceRadius
open MeasureTheory Set Filter SingularLearningTheory Asymptotics Real
open scoped Topology

variable {l m c : ℝ} {T U C : ℕ → ℝ}

theorem dyadic_bound {f g : ℝ → ℝ} {b a : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ᶠ t in atTop, 0 < g t)
    (ha : a < 1) (h : Tendsto (fun t => g (2 * t) / g t) atTop (𝓝 a))
    (hb : 0 < b) (hd : ∀ᶠ t in atTop, f t - f (2 * t) ≤ b * g t) :
    ∃ M > (0 : ℝ), ∀ᶠ t in atTop, f t ≤ M * g t := by
  obtain ⟨q, hq, hq'⟩ := exists_between ha
  let M := b / (1 - q)
  have hp : 0 < M := div_pos hb (sub_pos.mpr hq')
  have he : ∀ᶠ t in atTop, f t - M * g t ≤ f (2 * t) - M * g (2 * t) := by
    filter_upwards [hd, hg, h.eventually (gt_mem_nhds hq)] with t ht ht' hs
    have hr := mul_le_mul_of_nonneg_left ((div_lt_iff₀ ht').mp hs).le hp.le
    have hx : M * (1 - q) * g t = b * g t := by rw [show M * (1 - q) = b from
      div_mul_cancel₀ _ (sub_pos.mpr hq').ne']
    linarith only [ht, hr, hx]
  refine ⟨M, hp, ?_⟩
  obtain ⟨t₀, h₀⟩ := eventually_atTop.mp (he.and hg)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop t₀] with t ht h₁
  have hh := fun (s : ℝ) (hs : t ≤ s) => h₀ s (h₁.trans hs)
  have hu (j : ℕ) : f t - M * g t ≤ f (2 ^ j * t) - M * g (2 ^ j * t) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact ih.trans (hh _ (le_mul_of_one_le_left ht.le (one_le_pow₀ one_le_two))).1
  have hv := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const ht
  refine sub_nonpos.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds (hf.comp hv) ?_)
  exact fun j => (hu j).trans (sub_le_self _ (mul_nonneg hp.le
    (hh _ (le_mul_of_one_le_left ht.le (one_le_pow₀ one_le_two))).2.le))

theorem dyadic_laplace {f : ℝ → ℝ} {b r : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hr : r < l) (hb : 0 < b)
    (hd : ∀ᶠ t in atTop, f t - f (2 * t) ≤ b * (t ^ r * laplaceScale l m t)) :
    ∃ M > (0 : ℝ), ∀ᶠ t in atTop, f t ≤ M * (t ^ r * laplaceScale l m t) := by
  have hh := (laplaceScale_dilation l m two_pos).const_mul ((2 : ℝ) ^ r)
  rw [← rpow_add two_pos] at hh
  apply dyadic_bound (g := fun t => t ^ r * laplaceScale l m t) hf _
    (rpow_lt_one_of_one_lt_of_neg one_lt_two (show r + -l < 0 by linarith)) _ hb hd
  · filter_upwards [eventually_gt_atTop 1] with t ht
    exact mul_pos (rpow_pos_of_pos (zero_lt_one.trans ht) _) (laplaceScale_pos ht)
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [mul_rpow zero_le_two ht.le, mul_assoc, mul_div_assoc, mul_div_mul_left _ _
    (rpow_pos_of_pos ht r).ne']

end Rati.SLT.ConfidenceRadius
