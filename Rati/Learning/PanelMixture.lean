/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelModulus

/-! # Contraction along common mixtures

Mix both truths with a common background. The total triangular
discrimination decreases at least proportionally to the retained
fraction. The background can lie on the boundary of the model.
-/

noncomputable section
namespace Rati.Math.Triangular

theorem term_add {u v w z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    term (u+w) (v+z) ≤ term u v + term w z := by
  let t := vote (u+w) (v+z)
  have he : cost t (u+w) (v+z) = -term (u+w) (v+z) :=
    cost_vote (add_nonneg hu hw) (add_nonneg hv hz)
  have hl : cost t (u+w) (v+z) = cost t u v + cost t w z := by
    simpa only [one_mul] using cost_linear t u v w z 1 1
  linarith only [he, hl, cost_lower hu hv t, cost_lower hw hz t]

theorem term_background {u v w t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ht : 0 ≤ t) : term (w+t*u) (w+t*v) ≤ t * term u v := by
  simpa only [term_self, zero_add, term_scale] using
    term_add hw hw (mul_nonneg ht hu) (mul_nonneg ht hv)

end Rati.Math.Triangular

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
variable [TopologicalSpace W] {M : Mixtures W}

theorem AffineLaws.background (ha : AffineLaws M p) (N : I → ℕ)
    (x y z : W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    separation N p (M.mix z x t) (M.mix z y t) ≤ t * separation N p x y := by
  rw [separation_sum, separation_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm t]
  conv => rhs; rhs; rw [Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun a _ => ?_
  have he (w) := ha i a z w t ht
  dsimp only at he
  rw [he, he]
  exact term_background ((p _ _).nonneg _) ((p _ _).nonneg _)
    (mul_nonneg (sub_nonneg.mpr ht.2) ((p _ _).nonneg _)) ht.1

theorem AffineLaws.segment (ha : AffineLaws M p) (N : I → ℕ)
    (x y : W) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    separation N p (M.mix x y s) (M.mix x y t) ≤ (t-s) * separation N p x y := by
  rw [separation_sum, separation_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (t-s)]
  conv => rhs; rhs; rw [Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun a _ => ?_
  let w := (1-t) * p i x a + s * p i y a
  have hw : 0 ≤ w := add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) ((p i x).nonneg a))
    (mul_nonneg hs.1 ((p i y).nonneg a))
  have he : p i (M.mix x y s) a = w + (t-s) * p i x a := by
    refine (ha i a x y s hs).trans ?_
    unfold w
    ring
  have he' : p i (M.mix x y t) a = w + (t-s) * p i y a := by
    refine (ha i a x y t ht).trans ?_
    unfold w
    ring
  rw [he, he']
  exact term_background ((p _ _).nonneg _) ((p _ _).nonneg _) hw (sub_nonneg.mpr hst)

end Rati.Learning.Experiments.Panels
