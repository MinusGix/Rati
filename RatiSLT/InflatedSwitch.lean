/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PolynomialTransfer

/-! # Information just beyond a decision switch

Increasing the fraction by a small relative amount only
slightly increases the KL cost. The variance there is still
bounded by a constant times the original divergence.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L u : ℝ} {x y : unitInterval}

theorem Geometry.inflate (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k)
    (hl : 0 < L) (hu : u ∈ Ioc (0 : ℝ) (1 / 2))
    (hx : x.val ≤ 1 / 3) (hy : y.val = (1 + u) * x.val) :
    y.val ≤ 1 / 2 ∧
    divergence P y ≤ (1 + 3 * u * (L / k)) * divergence P x ∧
    (P y).expect (fun z => (logRatio (P 0) (P y) z - divergence P y) ^ 2) ≤
      4 * (L / k) * divergence P x := by
  have hu' := hu.1
  have hx' := x.property.1
  have hm : y.val ≤ 1 / 2 := by
    rw [hy]
    nlinarith [hu.2]
  have he : x.val ≤ y.val := by rw [hy]; nlinarith
  have hd := (h.bounds (x := x) (by linarith)).1
  have hh : L * B * x.val ^ 2 ≤ L / k * divergence P x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_left hd hl.le]
  refine ⟨hm, ?_, (h.variance y hm).trans ?_⟩
  · have hc : y.val ^ 2 - x.val ^ 2 ≤ 3 * u * x.val ^ 2 := by
      rw [hy, mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_right
        (show (1 + u) ^ 2 ≤ 1 + 3 * u by nlinarith [hu.2]) (sq_nonneg x.val)]
    linarith only [(h.growth x y he hm).2, mul_le_mul_of_nonneg_left hc (mul_pos hl hb).le,
      mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3 * u)]
  have hc : y.val ^ 2 ≤ 4 * x.val ^ 2 := by
    rw [hy, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hu.2]) (sq_nonneg x.val)
  linarith only [hh, mul_le_mul_of_nonneg_left hc (mul_pos hl hb).le]

end Rati.SLT.Switch
