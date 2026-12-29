/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelCurvature
import RatiSLT.ThresholdGeometry

/-! # A threshold test with two simultaneous guarantees

The slope of the discrimination term controls ordinary errors.
The exact divergence controls misses at zero.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y : W}
    [TopologicalSpace W] {M : Mixtures W}
    [DecidableEq I] {B k L : ℝ} {N : I → ℕ} {P : unitInterval → ProbDist (Data N Y) ℝ}
open LawFamily

def gateRate (k L : ℝ) := min (k / 4) (tiltSize k L * k / 2)

theorem gateRate_pos (hk : 0 < k) (hl : 0 < L) : 0 < gateRate k L := by
  have := tiltSize_pos hk hl
  unfold gateRate
  positivity

theorem panel_test (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) (h₀ : P 0 = joint N p x)
    (he : ∀ v : unitInterval, P v = joint N p (M.mix x y v.val))
    (hp : ∀ v a, 0 < P v a)
    (hb : 0 ≤ B) (hk : 0 < k) (hl : 0 < L)
    (h₁ : k * B ≤ separation N p x y) (h₂ : panelInfo N p x y ≤ L * B)
    (v : unitInterval) (hv : v.val ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ f : Data N Y → Bool,
    (∀ w ≥ 0, cutRisk P f w 0 ≤ w * exp (-divergence P v)) ∧
    ∀ u : unitInterval, cutRisk P f v.val u ≤
      2 * (|u.val - v.val| * exp (-(gateRate k L * B) * (u.val - v.val) ^ 2)) := by
  obtain ⟨f, hf⟩ := segment_threshold N x y h v.property
  refine ⟨gate (P 0) (P v) f, fun _ hw => gate_endpoint (hp 0) (hp v) hw f,
    gate_risk _ _ ?_ ?_⟩
  · intro u
    rw [cutRisk, he]
    have hm : gateRate k L * B ≤ separation N p x y / 4 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hb).trans (by linarith only [h₁])
    exact (hf u.val u.property).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hm) (sq_nonneg _))) (abs_nonneg _))
  intro u hut
  obtain ⟨s, hs, hh⟩ := panel_decay N h hx hy hv hut u.property.2 hb hk hl h₁ h₂
  refine ⟨s, hs, ?_⟩
  rw [h₀, he v, he u]
  refine hh.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) (sq_nonneg _)))
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) hb

end Rati.SLT.Switch
