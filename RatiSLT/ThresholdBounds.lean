/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelThreshold
import RatiSLT.ThresholdIntegral
import Rati.Learning.Minimax

/-! # Finite bounds on integrated regret at a decision threshold

Near the threshold, neighboring laws in total variation force
at least a quarter error throughout one of two intervals.
An exponential error bound yields the matching upper order.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Real
open scoped Topology

variable {Y : Type*} [Fintype Y] {P : unitInterval → ProbDist Y ℝ}
    {u v : unitInterval} {r a b : ℝ} {f : Y → Bool}

def cutRisk (P : unitInterval → ProbDist Y ℝ) (f : Y → Bool)
    (v : ℝ) (u : unitInterval) :=
  (P u).expect fun y => cutLoss u.val v (f y)

theorem cutRisk_nonneg (P : unitInterval → ProbDist Y ℝ) (f : Y → Bool)
    (v : ℝ) (u : unitInterval) : 0 ≤ cutRisk P f v u :=
  Finset.sum_nonneg fun y _ => mul_nonneg ((P u).nonneg y) (cutLoss_nonneg _ _ _)

theorem cutRisk_continuous (h : ∀ y, Continuous fun u => P u y) (v : ℝ) (f : Y → Bool) :
    Continuous (cutRisk P f v) := by
  refine continuous_finsetSum _ fun y _ => (h y).mul ?_
  cases hy : f y <;> simp only [cutLoss, hy, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem cutRisk_upper (h : ∀ y, Continuous fun u => P u y) (hr : 0 < r)
    (hv : b ∈ Icc (0 : ℝ) 1)
    (hh : ∀ u, cutRisk P f b u ≤ |u.val - b| * exp (-r * (u.val - b) ^ 2)) :
    (∫ u, cutRisk P f b u) ≤ 1 / r := by
  have hc : Continuous (fun u : unitInterval => |u.val - b| * exp (-r * (u.val - b) ^ 2)) :=
    by fun_prop
  exact (integral_mono
    ((cutRisk_continuous h b f).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) hh).trans (threshold_integral hr hv)

theorem cutRisk_lower (h : ∀ y, Continuous fun u => P u y) (f : Y → Bool)
    (ha : 0 < a) (hl : 2 * a ≤ v.val) (hr : v.val + 2 * a ≤ 1)
    (ht : ∀ u : unitInterval, |u.val - v.val| ≤ 2 * a → tvDist (P u) (P v) ≤ 1 / 4) :
    a ^ 2 / 4 ≤ ∫ u, cutRisk P f v.val u := by
  let z := fun y => if f y then (1 : ℝ) else 0
  have hz (u : unitInterval) (hu : |u.val - v.val| ≤ 2 * a) :
      |(P u).expect z - (P v).expect z| ≤ 1 / 4 :=
    (abs_expect_sub_le_tvDist _ _ _ (fun _ => by unfold z; split <;> norm_num)
      (fun _ => by unfold z; split <;> norm_num)).trans (ht u hu)
  have hi := cutRisk_continuous h v.val f
  have hn := cutRisk_nonneg P f v.val
  rcases le_total (1 / 2) ((P v).expect z) with he|he
  · refine le_trans ?_ (interval_floor hi hn (r := a / 4) (a := v.val + a)
      (by linarith) hr (by linarith) ?_)
    · exact le_of_eq (by ring)
    intro u hu
    have hp := abs_le.mp (hz u (abs_le.mpr (by constructor <;> linarith [hu.1, hu.2])))
    have hx : 1 / 4 ≤ (P u).expect z := by linarith only [hp.1, he]
    rw [div_eq_mul_one_div a]
    refine (mul_le_mul_of_nonneg_left hx ha.le).trans ?_
    rw [← ProbDist.expect_const_mul]
    refine ProbDist.expect_mono _ fun y => ?_
    unfold z cutLoss
    split
    · rw [mul_one]
      exact le_max_of_le_left (by linarith only [hu.1])
    rw [mul_zero]
    exact le_max_right _ _
  refine le_trans ?_ (interval_floor hi hn (r := a / 4) (a := v.val - 2 * a)
    (b := v.val - a) (by linarith) (by linarith) (by linarith) ?_)
  · exact le_of_eq (by ring)
  intro u hu
  have hp := abs_le.mp (hz u (abs_le.mpr (by constructor <;> linarith [hu.1, hu.2])))
  have hx : 1 / 4 ≤ (P u).expect (fun y => 1 - z y) := by
    rw [ProbDist.expect_sub, ProbDist.expect_const]
    linarith only [hp.2, he]
  rw [div_eq_mul_one_div a]
  refine (mul_le_mul_of_nonneg_left hx ha.le).trans ?_
  rw [← ProbDist.expect_const_mul]
  refine ProbDist.expect_mono _ fun y => ?_
  unfold z cutLoss
  split
  · rw [sub_self, mul_zero]
    exact le_max_right _ _
  rw [sub_zero, mul_one]
  exact le_max_of_le_left (by linarith only [hu.2])

end Rati.SLT.LawFamily
