/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RelativeCubic
import RatiSLT.PanelEntropy

/-! # Local relative entropy of independent affine experiments

The second and third moments needed for the approximation
are taken separately at each observation channel. There is
no upper bound on the number of replicates.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y z : W}
    [TopologicalSpace W] {M : Mixtures W} {t u s : ℝ}
    [DecidableEq I]

def panelExcess (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :=
  ∑ i, (N i : ℝ) * (ratioMoment (p i x) (p i y) 3 - 1)

theorem panel_cubic (N : I → ℕ) (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    |klDiv (joint N p (M.mix x y t)) (joint N p x) - t ^ 2 / 2 * panelInfo N p x y| ≤
      2 * t ^ 3 * panelExcess N p x y := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  rw [joint_kl N hx (panel_positive h hx hy ht'), panelInfo, panelExcess, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_left_comm (t ^ 2 / 2), mul_left_comm (2 * t ^ 3), ← mul_sub,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (mixture_cubic (hx i) (p i y) ht (fun a => h i a x y t ht')) (Nat.cast_nonneg _)

end Rati.SLT.Switch
