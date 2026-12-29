/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelLogRatio

/-! # Entropy growth on an affine panel

Both bounds add over independent records. The log likelihood
variance involves the sum of the one-person chi-squared distances,
even if the joint chi-squared distance is exponentially large.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y : W}
    [TopologicalSpace W] {M : Mixtures W} {t u : ℝ}

omit [Fintype I] in
theorem panel_positive (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ i a, 0 < p i (M.mix x y t) a := by
  intro i a
  exact (cell_pos (hx i a) (hy i a) ht).trans_eq (h i a x y t ht).symm

variable [DecidableEq I]

theorem panel_kl (N : I → ℕ) (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1 / 2) :
    let D := fun w => klDiv (joint N p (M.mix x y w)) (joint N p x)
    (u - t) * t * separation N p x y ≤ D u - D t ∧
    D u - D t ≤ (u - t) * (2 * u) * panelInfo N p x y := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨ht.trans htu, by linarith⟩
  have hh i := mixture_kl (p := p i x) (q := p i y)
    (r := p i (M.mix x y t)) (z := p i (M.mix x y u)) (hx i) (hy i) ht htu hu
    (fun a => h i a x y t ht') (fun a => h i a x y u hu')
  dsimp only
  rw [joint_kl N hx (panel_positive h hx hy hu'), joint_kl N hx (panel_positive h hx hy ht'),
    ← Finset.sum_sub_distrib, separation_sum, panelInfo, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hh i).1 (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, mul_left_comm ((u - t) * _)]
  exact mul_le_mul_of_nonneg_left (hh i).2 (Nat.cast_nonneg _)

theorem panel_variance (N : I → ℕ) (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    let Q := joint N p (M.mix x y t)
    let P := joint N p x
    Q.expect (fun w => (logRatio P Q w - klDiv Q P) ^ 2) ≤ 4 * t ^ 2 * panelInfo N p x y := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  refine (joint_log_variance N hx (panel_positive h hx hy ht')).trans ?_
  rw [panelInfo, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (4 * _)]
  exact mul_le_mul_of_nonneg_left (mixture_log_second (hx i) (hy i) ht
    (fun a => h i a x y t ht')) (Nat.cast_nonneg _)

end Rati.SLT.Switch
