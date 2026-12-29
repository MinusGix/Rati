/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PairedPanels
import RatiSLT.LinkedExpansion

/-! # Finite-sample bounds at the end of a pair of panels

With enough people, observations at two well separated
mismatches remove the cubic term in the mean. Moving the
mismatches close together leaves an ambiguity even when
there are many people and all earlier panels are retained.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open TwoReports Real
variable {d : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ}
variable {a b : ℕ → ℝ}
local instance : Nonempty Population := ⟨neutral⟩

theorem linked_accurate {z : ℝ} {m : ℕ} (hd : 0 < d)
    (hn : 2 ≤ (m : ℝ) * d ^ 10) (h : m * signContrast z μ ν ≤ 1) :
    |linkedMoment z 1 μ - linkedMoment z 1 ν| ≤ d ^ 5 := by
  have hm : 0 < (m : ℝ) := by
    by_contra! he
    linarith only [mul_nonpos_of_nonpos_of_nonneg he (pow_pos hd 10).le, hn]
  apply le_of_sq_le_sq _ (pow_pos hd 5).le
  rw [sq_abs, ← pow_mul, show 5 * 2 = 10 from rfl]
  apply le_of_mul_le_mul_left _ hm
  have hl : (linkedMoment z 1 μ - linkedMoment z 1 ν) ^ 2 ≤ 2 * signContrast z μ ν :=
    linked_le_triangular μ ν z
  linarith only [mul_le_mul_of_nonneg_left hl hm.le, h, hn]

theorem two_scale_precision (hd : 0 < D n) (hn : 2 ≤ (N n : ℝ) * D n ^ 10) :
    (oneSign (pairCounts N) (twoScales D)).modulus (2 * (n + 1)) (moment 1) ≤ 7 * D n ^ 4 := by
  refine (Schedule.modulus_le_iff _ _ (continuous_moment 1)).mpr fun μ ν hh => ?_
  let S := oneSign (pairCounts N) (twoScales D)
  have h₀ : 0 ≤ S.contrast (2 * n) μ ν := separation_nonneg _ _ _ _
  have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (N n)) (signContrast_nonneg (2 * D n) μ ν)
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (N n)) (signContrast_nonneg (D n / 2) μ ν)
  unfold S twoScales at h₀
  rw [twoScales, pair_contrast] at hh
  exact two_scale_bound hd
    (linked_accurate hd hn (by linarith only [hh, h₀, h₁, h₂]))
    (linked_accurate hd hn (by linarith only [hh, h₀, h₂]))

theorem close_scale_ambiguity (hd : 0 < D n) (hu : D n ≤ 1 / 4) (hn : 0 < N n) :
    noiseScale (10 * census N n) * (D n ^ 2 / 32) ≤
      (oneSign (pairCounts N) (closeScales N D)).modulus (2 * (n + 1)) (moment 1) := by
  obtain ⟨μ, ν, he, hh⟩ := response_collision hd
  let S := oneSign (pairCounts N) (closeScales N D)
  have h₀ : (0 : ℝ) ≤ 10 * census N n := by positivity
  have h : S.contrast (2 * (n + 1)) μ ν ≤ 1 + 10 * census N n := by
    have h₁ : S.contrast (2 * n) μ ν ≤ 2 * census (pairCounts N) (2 * n) :=
      contrast_ceiling S _ _ _
    rw [pair_census, Nat.cast_mul, Nat.cast_ofNat] at h₁
    unfold S closeScales at *
    rw [pair_contrast]
    linarith only [near_contrast hn hd hu he, h₁]
  have ht : noiseScale (10 * census N n) ^ 2 * S.contrast (2 * (n + 1)) μ ν ≤ 1 := by
    rw [noiseScale_sq h₀, inv_mul_le_iff₀ (by positivity : 0 < 1 + 10 * (census N n : ℝ))]
    simpa only [mul_one] using h
  refine (mul_le_mul_of_nonneg_left (responseGap_lower hd (by linarith only [hu]))
    (noiseScale_pos h₀).le).trans ?_
  rw [← hh]
  exact modulus_scaled (x := μ) (y := ν) (S.person_continuous _) (S.person_affine _)
    (continuous_moment _) (affine_mean (power_integrable _))
    ⟨(noiseScale_pos h₀).le, noiseScale_le h₀⟩ ht

end Rati.SLT.DiscountProbe.FreshPanel
