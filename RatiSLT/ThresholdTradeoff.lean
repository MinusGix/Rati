/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ThresholdShift
import Rati.Learning.RareOverlap

/-! # Endpoint reliability forces error on a whole interval

If laws up to w + 2a have likelihood second moment at most M
relative to the endpoint, any rule either misses the endpoint
with probability at least 1/(4M), or pays order a² on the slab.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Real
open scoped Topology

variable {Y : Type*} [Fintype Y] {P : unitInterval → ProbDist Y ℝ}
    {u v : unitInterval} {r a b : ℝ} {f : Y → Bool}
variable {w : ℝ}
open SampleConversion.Rare

theorem cutRisk_tradeoff (h : ∀ y, Continuous fun u => P u y) (f : Y → Bool)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : w + 2 * a ≤ 1)
    (hr : 0 < r) (hp : ∀ y, 0 < P 0 y)
    (hm : ∀ u : unitInterval, u.val ∈ Icc (w + a) (w + 2 * a) →
      secondMoment (P u) (P 0) ≤ r) :
    w / (4 * r) ≤ cutRisk P f w 0 ∨
      a ^ 2 / 2 ≤ ∫ u, cutRisk P f w u := by
  let g y : ℝ := if f y then 1 else 0
  let z y := 1 - g y
  have hz (y) : z y ∈ Icc (0 : ℝ) 1 := by
    unfold z g
    split <;> norm_num
  have he (u) : (P u).expect z = 1 - (P u).expect g := by
    rw [← (P u).expect_const 1, ← ProbDist.expect_sub]
  rcases le_total (1 / (4 * r)) ((P 0).expect z) with hh|hh
  · left
    rw [cutRisk_zero P f hw]
    rw [he 0] at hh
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hh hw
  right
  refine le_trans ?_ (interval_floor (cutRisk_continuous h w f) (cutRisk_nonneg P f w)
    (a := w + a) (r := a / 2) (by positivity) hb (by linarith) ?_)
  · exact le_of_eq (by ring)
  intro u hu
  have ht := test_secondMoment (P u) (P 0) hp z hz (2 * r)
  have hk := mul_le_mul_of_nonneg_left hh (sq_nonneg (2 * r))
  rw [show (2 * r) ^ 2 * (1 / (4 * r)) = r by field_simp; norm_num] at hk
  rw [he u] at ht
  have hu' : 1 / 2 ≤ (P u).expect g := by
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [hm u hu, hk, ht]
  rw [cutRisk_affine, max_eq_right (by linarith only [hu.1, ha] : w - u.val ≤ 0), zero_add,
    div_eq_mul_one_div]
  exact mul_le_mul (by linarith only [hu.1]) hu' (by norm_num) (by linarith only [hu.1, ha])

end Rati.SLT.LawFamily
