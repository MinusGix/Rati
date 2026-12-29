/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RadiusTransfer

/-! # Regret in units of a squared resolution

Divide by the cost slope and the mass of the continuous part,
then multiply by B. In these units the endpoint stake is exp U - 1.
Lower bounds hold for every deterministic policy.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U w : ℝ} {x : unitInterval}

def loss (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (B U w : ℝ) :=
  (exp U - 1) * miss (P 0) f + B * ∫ x, cutRisk P f w x

theorem endpoint_part (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (hb : 0 ≤ B)
    (U w : ℝ) : (exp U - 1) * miss (P 0) f ≤ loss P f B U w :=
  le_add_of_nonneg_right (mul_nonneg hb (integral_nonneg (cutRisk_nonneg P f w)))

theorem slab_part (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (B w : ℝ) (hu : 0 ≤ U) :
    B * (∫ x, cutRisk P f w x) ≤ loss P f B U w :=
  le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hu)) (miss_nonneg _ _))

theorem Geometry.window (h : Geometry P B k L) (f : A → Bool)
    (hx : AtRadius P U x) (hw : 0 ≤ w) (ht : w < x.val)
    (hh : ∀ y : unitInterval, y.val ≤ (w + x.val) / 2 → miss (P y) f ≤ 1 / 2) :
    (x.val - w) ^ 2 / 32 ≤ ∫ y, cutRisk P f w y := by
  let a := (x.val - w) / 4
  have ha : 0 < a := by unfold a; linarith
  have hm : w + 2 * a = (w + x.val) / 2 := by unfold a; ring
  refine le_trans ?_ (interval_floor (cutRisk_continuous h.continuous w f)
    (cutRisk_nonneg P f w) (a := w + a) (b := w + 2 * a) (r := a / 2)
    (by positivity) (by linarith only [hm, ht, hx.half]) (by linarith) ?_)
  · unfold a
    exact le_of_eq (by ring)
  intro y hy
  rw [cutRisk_miss_right P f y (by linarith only [ha, hy.1]), div_eq_mul_one_div]
  have he := hh y (hy.2.trans_eq hm)
  exact mul_le_mul (by linarith only [hy.1]) (by linarith only [he])
    (by norm_num) (by linarith only [ha, hy.1])

theorem Geometry.wide (h : Geometry P B k L) (f : A → Bool)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U)
    (hx : AtRadius P U x) (hw : 0 ≤ w) (ht : w < x.val)
    (hd : 64 * L / k ^ 2 ≤ B * (x.val - w) ^ 2) :
    min (k / 16) (1 / 32) * (B * (x.val - w) ^ 2) ≤ loss P f B U w := by
  let σ := slack B k x.val w
  have hn := mul_nonneg hb.le (sq_nonneg (x.val - w))
  rcases le_total (miss (P 0) f) (exp (-(U - σ)) / 4) with hm|hm
  · have he := h.window f hx hw ht fun _ hy => h.miss_inside hb hk hl hx hw ht hd hm hy
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans (le_trans ?_
      (slab_part P f B w hu))
    linarith only [mul_le_mul_of_nonneg_left he hb.le]
  have he : σ ≤ U := by
    have hv := (h.bounds hx.half).1.trans hx.cost
    have hg := mul_nonneg (mul_nonneg (mul_pos hk hb).le x.property.1) hw
    unfold σ slack
    linarith only [hv, hg, hu]
  have ha : σ ≤ (exp U - 1) * exp (-(U - σ)) := by
    rw [sub_mul, one_mul, ← exp_add, show U + -(U - σ) = σ by ring]
    linarith only [add_one_le_exp σ, exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr he))]
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans (le_trans ?_
    (endpoint_part P f hb.le U w))
  have hh := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (one_le_exp_iff.mpr hu))
  have hv : k / 4 * (B * (x.val - w) ^ 2) ≤ σ := (slack_bounds hb hk hw ht).1
  linarith only [hh, hv, ha]

end Rati.SLT.Switch
