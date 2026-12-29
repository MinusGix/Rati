/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryModulus

/-! # Large opposite stakes force proportional separation

Move two truths along their common segment until their gaps
are equal in magnitude. The overlap at these intermediate
points forces separation at the original endpoints.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
variable [TopologicalSpace W] {M : Mixtures W}
variable [CompactSpace W] [Nonempty W] {t r a b : ℝ}

theorem opposed_separation (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (hr : opposition N p g < r)
    (hx : r ≤ g x) (hy : g y ≤ -r) :
    g x - g y ≤ 2 * r * separation N p x y := by
  have hr' := (opposition_nonneg N hp hg).trans_lt hr
  have hxy : 0 < g x - g y := by linarith only [hr', hx, hy]
  have hi := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (hg.comp (M.line y x)).continuousOn
  rw [Function.comp_apply, Function.comp_apply, M.left, M.right] at hi
  obtain ⟨s, hs, h₁⟩ := hi (show -r ∈ Icc (g y) (g x) from
    ⟨hy, by linarith only [hx, hr']⟩)
  obtain ⟨t, ht, h₂⟩ := hi (show r ∈ Icc (g y) (g x) from
    ⟨by linarith only [hy, hr'], hx⟩)
  change g (M.mix y x s) = -r at h₁
  change g (M.mix y x t) = r at h₂
  have h₃ : 1 < separation N p (M.mix y x s) (M.mix y x t) := by
    by_contra! hh
    rw [separation_comm] at hh
    have hb := (stake_le_opposition hp hg hh).trans_lt hr
    rw [stake, h₂, h₁, neg_neg, min_self] at hb
    exact hb.not_ge (le_max_right _ _)
  have he : (t - s) * (g x - g y) = 2 * r := by
    rw [hm _ _ _ hs] at h₁
    rw [hm _ _ _ ht] at h₂
    linarith only [h₁, h₂]
  have hst : s ≤ t := sub_nonneg.mp
    (nonneg_of_mul_nonneg_left (he.symm ▸ (show 0 ≤ 2*r by positivity)) hxy)
  have h₄ := h₃.le.trans (ha.segment N y x hs ht hst)
  rw [separation_comm N p y x] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₄ hxy.le
  rw [one_mul, mul_right_comm, he] at h₅
  exact h₅

end Rati.Learning.Experiments.Panels
