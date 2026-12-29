/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.RootSwitch
import RatiSLTExamples.ContaminationRates

/-! # The sharp penalty for a shrinking point mass

At the square-root price, multiplying the atom mass by the
inverse resolution gives the exact parameter controlling the
ratio to atom-free Bayes regret.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule} {P : ℕ → unitInterval}

theorem root_switch_rate (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : ∀ᶠ n in atTop, (P n).val ≤ 1 / 2) :
    (fun n => switchRisk S (P n) n (rootExposure S n)) =Θ[atTop]
      fun n => (1 + log (1 + (P n).val * rootExposure S n)) / rootExposure S n := by
  have he := (root_grows hs).eventually (eventually_ge_atTop 2)
  have hc : ∀ᶠ n in atTop,
      0 < S.exposure n ∧ S.exposure n ≤ (1 + rootExposure S n) ^ 2 := by
    filter_upwards [he] with n hn
    have hx : rootExposure S n ^ 2 = S.exposure n := sq_sqrt (S.exposure_nonneg n)
    constructor <;> nlinarith
  refine (fast_switch_rate hi P he hc).trans
    (Spike.order_of_bounds (b := 4) (by norm_num : (0 : ℝ) < 1 / 8) ?_ ?_)
  · filter_upwards [he] with n hn
    exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg
      (le_add_of_nonneg_right (mul_nonneg (P n).property.1 (zero_le_two.trans hn)))))
      (zero_lt_two.trans_le hn)
  filter_upwards [he, hp] with n hn hm
  have hh := root_switch_bounds hn hm
  rwa [show rootExposure S n ^ 2 = S.exposure n from sq_sqrt (S.exposure_nonneg n)] at hh

def atomPenalty (S : Schedule) (P : ℕ → unitInterval) (n : ℕ) :=
  switchRisk S (P n) n (rootExposure S n) / switchRisk S 0 n (rootExposure S n)

theorem atom_penalty_rate (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : ∀ᶠ n in atTop, (P n).val ≤ 1 / 2) :
    atomPenalty S P =Θ[atTop] fun n => 1 + log (1 + (P n).val * rootExposure S n) := by
  have hz := root_switch_rate (P := fun _ => 0) hi hs (.of_forall fun _ => by norm_num)
  refine ((root_switch_rate hi hs hp).div hz).trans_eventuallyEq ?_
  filter_upwards [(root_grows hs).eventually (eventually_gt_atTop 0)] with n hn
  simp [div_mul_cancel₀ _ hn.ne']

theorem atom_penalty_diverges (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : ∀ᶠ n in atTop, (P n).val ≤ 1 / 2) :
    Tendsto (atomPenalty S P) atTop atTop ↔
      Tendsto (fun n => (P n).val * rootExposure S n) atTop atTop := by
  have hn (n) : 0 ≤ atomPenalty S P n := div_nonneg
    ((S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _)
    ((S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _)
  have hu (n) : 0 ≤ 1 + log (1 + (P n).val * rootExposure S n) :=
    add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_right
      (mul_nonneg (P n).property.1 (sqrt_nonneg _))))
  have h := (atom_penalty_rate hi hs hp).tendsto_norm_atTop_iff
  simp only [Function.comp_def, Real.norm_of_nonneg (hn _), Real.norm_of_nonneg (hu _)] at h
  rw [h]
  constructor
  · intro hh
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hh.eventually (eventually_ge_atTop (1 + log (1 + |b|)))] with n he
    have hx := (log_le_log_iff (by positivity) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (P n).property.1 (sqrt_nonneg _)))).mp (le_of_add_le_add_left he)
    exact (le_abs_self b).trans (le_of_add_le_add_left hx)
  intro hh
  exact tendsto_atTop_add_const_left _ _
    (tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ hh))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
