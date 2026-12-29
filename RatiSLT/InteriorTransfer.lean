/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CalibratedLoss

/-! # Interior errors away from the information radius

The variance transfer bound gives an inverse square tail
in distance to the information radius. The endpoint term
obeys the same bound, despite its exponential weight.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool}

theorem Geometry.endpoint_bound (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hu : 0 ≤ U) (hx : AtRadius P U x)
    (he : divergence P x = U) (hw : 0 < w) (ht : w ≤ x.val) (hz : 1 ≤ B * x.val ^ 2) :
    exp U * miss (P 0) f ≤ (2 + ruleConstant k ^ 2) * (B * x.val ^ 2) := by
  have hh := h.optimal_upper hf hb hk hu hx he hw (ht.trans hx.half)
  rw [max_eq_left ht] at hh
  have hm := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr ht) (sub_le_self x.val hw.le) 2) hb.le
  have hl := endpoint_part P f hb.le U w
  have hs := sq_nonneg (√B * (x.val - w) - ruleConstant k)
  rw [sub_sq, mul_pow, sq_sqrt hb.le] at hs
  rw [add_sq, mul_pow, sq_sqrt hb.le] at hh
  linarith only [hm, hl, hs, hh, hz, miss_le_one (P 0) f,
    le_mul_of_one_le_right (sq_nonneg (ruleConstant k)) hz]

def insideCost (k L : ℝ) := 4 * (2 * (2 + ruleConstant k ^ 2) + L) / k ^ 2

theorem transfer_square {m a e σ v : ℝ} (hs : 0 < σ) (hm : 0 ≤ m)
    (ha : exp U * m ≤ a) (hv : e ≤ exp (U - σ) * m + v / σ ^ 2) :
    e * σ ^ 2 ≤ 2 * a + v := by
  have he := quadratic_le_exp_of_nonneg hs.le
  have hh : σ ^ 2 ≤ 2 * exp σ := by linarith only [he, hs]
  refine (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans ?_
  rw [add_mul, div_mul_cancel₀ _ (by positivity : σ ^ 2 ≠ 0)]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (exp_pos _).le hm)).trans ?_
  rw [show exp (U - σ) * m * (2 * exp σ) = 2 * (exp (U - σ) * exp σ * m) by ring,
    ← exp_add, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left ha zero_le_two

theorem Geometry.interior_error (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U) (hx : AtRadius P U x)
    (he : divergence P x = U) (hw : 0 < w) (ht : w ≤ x.val) (hz : 1 ≤ B * x.val ^ 2)
    (hy : y.val < x.val) :
    miss (P y) f * (√B * (x.val - y.val)) ^ 2 ≤ insideCost k L := by
  let σ := k * B * x.val * (x.val - y.val) / 2
  have hx' := hw.trans_le ht
  have hd := sub_pos.mpr hy
  have hs : 0 < σ := by unfold σ; positivity
  have ha : divergence P y + σ ≤ U - σ := by
    unfold σ
    linarith only [(h.growth y x hy.le hx.half).1, he,
      mul_nonneg (mul_nonneg (mul_pos hk hb).le y.property.1) hd.le]
  have hh := transfer_square hs (miss_nonneg _ _)
    (h.endpoint_bound hf hb hk hu hx he hw ht hz)
    (miss_transfer (h.positive 0) (h.positive y) f hs ha)
  have hv := (h.variance y (hy.le.trans hx.half)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y.property.1 hy.le 2) (mul_pos hl hb).le)
  rw [insideCost, mul_pow, sq_sqrt hb.le, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le hz)).mp
  unfold σ at hh
  unfold divergence at hv
  linarith only [hh, hv]

end Rati.SLT.Switch
