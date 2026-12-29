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

omit [CompactSpace W] [Nonempty W] in
/-- Moving the endpoints to equal and opposite levels bounds the
new distance by the old distance times the fraction of the segment retained. -/
theorem opposed_levels (N : I → ℕ) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (hr' : 0 < r)
    (hx : r ≤ g x) (hy : g y ≤ -r) :
    ∃ v w, g v = r ∧ g w = -r ∧
      separation N p v w * (g x - g y) ≤ 2*r * separation N p x y := by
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
  have he : (t - s) * (g x - g y) = 2 * r := by
    rw [hm _ _ _ hs] at h₁
    rw [hm _ _ _ ht] at h₂
    linarith only [h₁, h₂]
  have hst : s ≤ t := sub_nonneg.mp
    (nonneg_of_mul_nonneg_left (he.symm ▸ (show 0 ≤ 2*r by positivity)) hxy)
  refine ⟨M.mix y x t, M.mix y x s, h₂, h₁, ?_⟩
  rw [separation_comm, separation_comm N p x y]
  refine (mul_le_mul_of_nonneg_right (ha.segment N y x hs ht hst) hxy.le).trans_eq ?_
  rw [mul_right_comm, he]

theorem opposed_separation (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (hr : opposition N p g < r)
    (hx : r ≤ g x) (hy : g y ≤ -r) :
    g x - g y ≤ 2 * r * separation N p x y := by
  have hr' := (opposition_nonneg N hp hg).trans_lt hr
  obtain ⟨v, w, hv, hw, hd⟩ := opposed_levels N ha hg hm hr' hx hy
  have h₃ : 1 < separation N p v w := by
    by_contra! hh
    have hb := (stake_le_opposition hp hg hh).trans_lt hr
    rw [stake, hv, hw, neg_neg, min_self] at hb
    exact hb.not_ge (le_max_right _ _)
  exact (le_mul_of_one_le_left (by linarith only [hr', hx, hy] : 0 ≤ g x - g y) h₃.le).trans hd

end Rati.Learning.Experiments.Panels
