/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelEstimator

/-! # The modulus seen from any two truths

Symmetric mixing rescales a gap linearly and the corresponding
triangular discrimination quadratically.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
variable [TopologicalSpace W] {M : Mixtures W}
variable [CompactSpace W] [Nonempty W] {t r a b : ℝ}

theorem modulus_scaled (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t ^ 2 * separation N p x y ≤ 1) :
    t * (g x - g y) ≤ modulus N p g := by
  let s := (1 - t) / 2
  have hs : 0 ≤ s := by unfold s; linarith only [ht.2]
  have hs' : 0 ≤ 1 - s := by unfold s; linarith only [ht.1]
  have he : 1 - 2*s = t := by unfold s; ring
  let f (w) := (counts N p w, g w)
  have hc (v w : W) : (1-s) • f v + s • f w ∈ range f :=
    ha.convex_counts N hm ⟨v,rfl⟩ ⟨w,rfl⟩ hs' hs (sub_add_cancel _ _)
  obtain ⟨v, hv⟩ := hc x y
  obtain ⟨w, hw⟩ := hc y x
  have hd : separation N p v w ≤ 1 := by
    change distance (f v).1 (f w).1 ≤ 1
    rw [hv, hw]
    simp only [Prod.fst_add, Prod.smul_fst, distance_mix, he, f]
    exact h
  refine (modulus_greatest N hp hg).2 ⟨v, w, hd, ?_⟩
  change _ = (f v).2 - (f w).2
  rw [hv, hw]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, f]
  unfold s
  ring

end Rati.Learning.Experiments.Panels
