/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelEntropy
import RatiSLT.PanelLogMoment

/-! # Testing a panel against its pure reference

Under the alternative at u ≥ t, the lower tail of the log
likelihood designed at t has quadratic decay in u - t.
The centering is exact at t.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y : W}
    [TopologicalSpace W] {M : Mixtures W} {t u s : ℝ}
    [DecidableEq I]

theorem panel_log_moment (N : I → ℕ) (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) (ht : t ∈ Ioc (0 : ℝ) (1 / 2))
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (htu : t ≤ u) (hu : u ≤ 1) :
    let Q := joint N p (M.mix x y t)
    let P := joint N p x
    (joint N p (M.mix x y u)).expect (fun w => exp (s / t * (klDiv Q P - logRatio P Q w))) ≤
      exp (4 * s ^ 2 * panelInfo N p x y - (u - t) * s * separation N p x y) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨ht'.1.trans htu, hu⟩
  let b := fun i => -(s / t * klDiv (p i (M.mix x y t)) (p i x)) +
      4 * s ^ 2 * (p i x).referenceDistance (p i x) (p i y) -
        (u - t) * s * (p i x).triangular (p i y)
  have hh := joint_log_moment (v := M.mix x y u) (θ := s / t)
    N hx (panel_positive h hx hy ht') b (fun i =>
      mixture_log_moment (hx i) (hy i) ht hs htu (fun a => h i a x y t ht')
        (fun a => h i a x y u hu'))
  dsimp only
  have he (a b : ℝ) : exp (s / t * (a - b)) = exp (s / t * a) * exp (-(s / t * b)) := by
    rw [mul_sub, sub_eq_add_neg, exp_add]
  simp only [he, ProbDist.expect_const_mul]
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_
  rw [← exp_add, joint_kl N hx (panel_positive h hx hy ht'), panelInfo,
    separation_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold b ProbDist.triangular
  ring

end Rati.SLT.Switch
