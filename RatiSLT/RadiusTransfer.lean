/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InformationRadius
import RatiSLT.LikelihoodTransfer

/-! # Transferring a small probability inside the information radius

When the radius exceeds the decision switch by many resolutions,
the first half of that interval has enough slack in log likelihood
to absorb both the variance and a polynomial factor in the error.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w : ℝ} {x y : unitInterval}
variable {f : A → Bool}

def slack (B k t w : ℝ) := k * B * t * (t - w) / 4

theorem slack_bounds (hB : 0 < B) (hk : 0 < k) (hw : 0 ≤ w) (ht : w < t) :
    k / 4 * (B * (t - w) ^ 2) ≤ slack B k t w ∧ 0 < slack B k t w := by
  have h := sub_pos.mpr ht
  unfold slack
  constructor
  · linarith only [mul_nonneg (mul_nonneg (mul_pos hk hB).le h.le) hw]
  have := hw.trans_lt ht
  positivity

theorem Geometry.slack_le (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k)
    (hx : AtRadius P U x) (hy : y.val ≤ (w + x.val) / 2) (hw : w < x.val) :
    divergence P y + slack B k x.val w ≤ U - slack B k x.val w := by
  have he : y.val ≤ x.val := by linarith
  have ht := (h.growth y x he hx.half).1
  have ha : x.val * (x.val - w) ≤ 2 * (x.val ^ 2 - y.val ^ 2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hy x.property.1,
      mul_le_mul_of_nonneg_right he y.property.1]
  unfold slack
  linarith only [ht, hx.cost, mul_le_mul_of_nonneg_left ha (mul_pos hk hb).le]

theorem Geometry.miss_inside (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k) (hl : 0 < L)
    (hx : AtRadius P U x) (hw : 0 ≤ w) (ht : w < x.val)
    (hd : 64 * L / k ^ 2 ≤ B * (x.val - w) ^ 2)
    (hm : miss (P 0) f ≤ exp (-(U - slack B k x.val w)) / 4)
    (hy : y.val ≤ (w + x.val) / 2) : miss (P y) f ≤ 1 / 2 := by
  let σ := slack B k x.val w
  have hs : 0 < σ := (slack_bounds hb hk hw ht).2
  have hh := miss_transfer (h.positive 0) (h.positive y) f hs (h.slack_le hb hk hx hy ht)
  have he : exp (U - σ) * miss (P 0) f ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_eq ?_
    change exp (U - σ) * (exp (-(U - σ)) / 4) = _
    rw [← mul_div_assoc, ← exp_add, add_neg_cancel, exp_zero]
  have hq : L * B * y.val ^ 2 ≤ 1 / 4 * σ ^ 2 := by
    have he' : y.val ^ 2 ≤ x.val ^ 2 :=
      pow_le_pow_left₀ y.property.1 (by linarith only [ht, hy]) 2
    refine (mul_le_mul_of_nonneg_left he' (mul_pos hl hb).le).trans ?_
    have h₁ := (div_le_iff₀ (by positivity : 0 < k ^ 2)).mp hd
    unfold σ slack
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hb.le (sq_nonneg x.val))]
  have hy' : y.val ≤ 1 / 2 := by linarith only [hy, ht, hx.half]
  refine hh.trans ?_
  nth_rw 1 [show (1 : ℝ) / 2 = 1 / 4 + 1 / 4 by norm_num]
  exact add_le_add he ((div_le_iff₀ (by positivity)).mpr ((h.variance y hy').trans hq))

end Rati.SLT.Switch
