/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelTilt
import Rati.Learning.PanelMixture

/-! # Testing a single endpoint against all alternatives

If the stakes of nearby mistakes are bounded by one, a single
additive statistic has an exponential error bound in those stakes.
Only the control of alternatives near the endpoint is needed.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
    {s : (Σ i, Y i) → ℝ} {t : ℝ}
variable [TopologicalSpace W] {M : Mixtures W}

/-- A local comparison with a fixed truth extends along each mixture segment. -/
theorem endpoint_growth (ha : AffineLaws M p) (hm : M.Affine g) (hx : g x = 0)
    (h : ∀ w, separation N p x w ≤ 1 → g w ≤ 1) (y : W) :
    g y ≤ 1 + separation N p x y := by
  have hh : 1 ≤ 1 + separation N p x y :=
    le_add_of_nonneg_right (separation_nonneg _ _ _ _)
  have hp := zero_lt_one.trans_le hh
  have ht : (1 + separation N p x y)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ hh⟩
  have he := ha.segment N x y (left_mem_Icc.mpr zero_le_one) ht ht.1
  rw [M.left, sub_zero] at he
  have hu := h _ (he.trans ((inv_mul_le_iff₀ hp).mpr (by simp)))
  rwa [hm _ _ _ ht, hx, mul_zero, zero_add, inv_mul_le_iff₀ hp, mul_one] at hu

variable [CompactSpace W]

theorem endpoint_score (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (hx : g x = 0)
    (h : ∀ w, separation N p x w ≤ 1 → g w ≤ 1) :
    ∃ s : (Σ i, Y i) → ℝ, ∃ c : ℝ, (∀ j, s j ∈ Icc (-1 : ℝ) 1) ∧
      c + 2 * linear s (counts N p x) ≤ 1 - quadratic s (counts N p x) ∧
      ∀ w, g w + quadratic s (counts N p w) ≤ c + 2 * linear s (counts N p w) := by
  let T := range fun w => (counts N p w, g w)
  have hk : IsCompact T := isCompact_range ((hp.counts_continuous N).prodMk hg)
  have hn : ∀ z ∈ T, ∀ j, 0 ≤ z.1 j := by
    rintro _ ⟨w, rfl⟩
    exact counts_nonneg N p w
  let u := (counts N p x, (1 : ℝ))
  have hu : ∀ z ∈ ({u} : Set _), ∀ j, 0 ≤ z.1 j := by
    rintro _ rfl
    exact counts_nonneg N p x
  have he : ∀ z ∈ T, ∀ v ∈ ({u} : Set _), z.2 - v.2 ≤ 1 * distance z.1 v.1 := by
    rintro _ ⟨w, rfl⟩ _ rfl
    change g w - 1 ≤ 1 * separation N p w x
    rw [one_mul, separation_comm]
    linarith only [endpoint_growth ha hm hx h w]
  obtain ⟨s, c, hs, hh, hl⟩ := threshold_score hk (ha.convex_counts N hm)
    ⟨_, x, rfl⟩ hn isCompact_singleton (convex_singleton u) (singleton_nonempty u) hu
    zero_le_one he
  refine ⟨s, c, hs, ?_, fun w => ?_⟩
  · simpa only [u, mul_one, one_mul] using hl u (mem_singleton _)
  simpa only [mul_one, one_mul] using hh (counts N p w, g w) ⟨w, rfl⟩

/-- One statistic controls the false alarm at x and has exponentially
small chances of a miss as the normalized stake g grows. -/
theorem endpoint_tilt [DecidableEq I] (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (hx : g x = 0)
    (h : ∀ w, separation N p x w ≤ 1 → g w ≤ 1) :
    ∃ f : Data N Y → ℝ, (joint N p x).expect (fun w => exp (f w)) ≤ 1 ∧
      ∀ y, (joint N p y).expect (fun w => exp (-f w)) ≤ exp ((1 - g y) / 4) := by
  obtain ⟨s, c, hs, hh, hl⟩ := endpoint_score hp ha hg hm hx h
  refine ⟨fun w => (c - 1) / 4 + 1 / 2 * total N s w, ?_, fun y => ?_⟩
  · simp only [exp_add, ProbDist.expect_const_mul]
    have ht := total_tilt N p x hs (t := 1 / 2) (by norm_num)
    apply (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans
    rw [← exp_add, exp_le_one_iff]
    linarith only [hh]
  simp only [neg_add, ← neg_mul, exp_add, ProbDist.expect_const_mul]
  have ht := total_tilt N p y hs (t := -(1 / 2)) (by norm_num)
  apply (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  linarith only [hl y]

end Rati.Learning.Experiments.Panels
