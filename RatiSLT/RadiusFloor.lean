/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RadiusWindow

/-! # The cost of a short interval near the endpoint

A bounded likelihood budget suffices here. The bound must still
cover a vanishing fraction of one resolution, since an atom with
arbitrarily small mass can matter at very high prices.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w : ℝ} {x y : unitInterval}

theorem Geometry.bounded_miss (h : Geometry P B k L) (f : A → Bool)
    (hb : 0 < B) (hl : 0 < L) (hy : y.val ≤ 1 / 2) (ht : L * B * y.val ^ 2 ≤ t)
    (hm : miss (P 0) f ≤ exp (-(3 * t + 2)) / 4) :
    miss (P y) f ≤ 1 / 2 := by
  have ht' := (mul_nonneg (mul_pos hl hb).le (sq_nonneg y.val)).trans ht
  have hs : 0 < 2 * (t + 1) := by positivity
  have hv := (h.bounds hy).2.trans ht
  have hh := miss_transfer (h.positive 0) (h.positive y) f hs
    (show divergence P y + 2 * (t + 1) ≤ 3 * t + 2 by linarith)
  have he : exp (3 * t + 2) * miss (P 0) f ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_eq ?_
    rw [← mul_div_assoc, ← exp_add, add_neg_cancel, exp_zero]
  refine hh.trans ?_
  rw [show (1 : ℝ) / 2 = 1 / 4 + 1 / 4 by norm_num]
  refine add_le_add he ((div_le_iff₀ (by positivity)).mpr ((h.variance y hy).trans
    (ht.trans ?_)))
  nlinarith [sq_nonneg t]

theorem Geometry.short (h : Geometry P B k L) (f : A → Bool)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U)
    (hx : AtRadius P U x) (hw : 0 ≤ w) (hv : w < x.val)
    (ht : L * B * x.val ^ 2 ≤ t) :
    min (k * exp (-(3 * t + 2)) / 4) (1 / 32) * (B * (x.val - w) ^ 2) ≤
      loss P f B U w := by
  have hn := mul_nonneg hb.le (sq_nonneg (x.val - w))
  rcases le_total (miss (P 0) f) (exp (-(3 * t + 2)) / 4) with hm|hm
  · have he := h.window f hx hw hv (by
      intro y hy
      have hxy : y.val ≤ x.val := by linarith
      exact h.bounded_miss f hb hl (hxy.trans hx.half) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ y.property.1 hxy 2) (mul_pos hl hb).le).trans ht) hm)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans (le_trans ?_
      (slab_part P f B w hu))
    linarith only [mul_le_mul_of_nonneg_left he hb.le]
  have he : k * B * (x.val - w) ^ 2 ≤ exp U - 1 := by
    have hx' := (h.bounds hx.half).1.trans hx.cost
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hv.le)
      (sub_le_self _ hw) 2) (mul_pos hk hb).le).trans (by linarith only [hx', add_one_le_exp U])
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans (le_trans ?_
    (endpoint_part P f hb.le U w))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul he hm (by positivity)
    (sub_nonneg.mpr (one_le_exp_iff.mpr hu)))

end Rati.SLT.Switch
