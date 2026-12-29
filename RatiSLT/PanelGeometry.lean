/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelGate

/-! # Information geometry from a pair of endpoint laws

Use a lower bound on the sum of triangular discriminations
and an upper bound on the sum of reference chi-squared
distances. Both bounds have the same exposure scale B.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y : W}
    [TopologicalSpace W] {M : Mixtures W}
    [DecidableEq I] {B k L : ℝ} {N : I → ℕ} {P : unitInterval → ProbDist (Data N Y) ℝ}
open LawFamily

theorem panel_geometry (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) (h₀ : P 0 = joint N p x)
    (he : ∀ v : unitInterval, P v = joint N p (M.mix x y v.val))
    (hp : ∀ v a, 0 < P v a) (hc : ∀ a, Continuous fun v => P v a)
    (hb : 0 ≤ B) (hk : 0 < k) (hl : 0 < L)
    (h₁ : k * B ≤ separation N p x y) (h₂ : panelInfo N p x y ≤ L * B) :
    Geometry P B (gateRate k L) (4 * L) := by
  refine ⟨hp, hc, ?_, ?_, panel_test h hx hy h₀ he hp hb hk hl h₁ h₂⟩
  · intro v w hv hw
    have hh := panel_growth N h hx hy v.property.1 hv hw
    have hn := sub_nonneg.mpr (pow_le_pow_left₀ v.property.1 hv 2)
    rw [divergence, divergence, h₀, he v, he w]
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ hn) hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right ?_ hn)⟩
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hb).trans ?_
      linarith only [h₁]
    linarith only [h₂, mul_nonneg hl.le hb]
  intro v hv
  rw [divergence, h₀, he v]
  refine (panel_variance N h hx hy ⟨v.property.1, hv⟩).trans ?_
  exact (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 4 * v.val ^ 2)).trans_eq (by ring)

end Rati.SLT.Switch
