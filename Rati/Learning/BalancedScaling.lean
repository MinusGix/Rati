/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BalancedMargin

/-! # Shrinking a pair of opposite stakes

Move two populations symmetrically toward their midpoint.
Their common stake scales linearly and their discrimination
scales quadratically.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
    [TopologicalSpace W] [CompactSpace W] {M : Mixtures W} {t : ℝ}

theorem balanced_abs (hp : ContinuousLaws p) (hg : Continuous g)
    (h : separation N p x y ≤ 2) (he : g x = -g y) :
    |g x| ≤ balancedMargin N p g := by
  have hh := ((balanced_le_iff (N := N) (a := balancedMargin N p g) hp hg).mp le_rfl).2
  apply abs_le.mpr
  refine ⟨neg_le.mp ?_, hh x y h he⟩
  rw [he, neg_neg]
  exact hh y x ((separation_comm _ _ _ _).le.trans h) (by rw [he, neg_neg])

theorem balanced_scaled (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t ^ 2 * separation N p x y ≤ 2) (he : g x = -g y) :
    t * |g x| ≤ balancedMargin N p g := by
  let s := (1 - t) / 2
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    unfold s
    constructor <;> linarith only [ht.1, ht.2]
  have hd : separation N p (M.mix x y s) (M.mix y x s) ≤ 2 := by
    rw [ha.symmetric_mix _ _ _ hs, show 1 - 2 * s = t by unfold s; ring]
    exact h
  have hv : g (M.mix x y s) = t * g x := by
    rw [hm _ _ _ hs, he]
    unfold s
    ring
  have hw : g (M.mix x y s) = -g (M.mix y x s) := by
    rw [hv, hm _ _ _ hs, he]
    unfold s
    ring
  simpa only [hv, abs_mul, abs_of_nonneg ht.1] using balanced_abs hp hg hd hw

end Rati.Learning.Experiments.Panels
