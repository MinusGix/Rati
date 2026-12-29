/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TwoStateLimit
import Rati.Learning.TwoPointLoss

/-! # Supplementing an experiment with a chance of full disclosure

Perfect disclosure makes the original observation irrelevant to
the optimal decision. On silence the observation retains its
ordinary decision value under the reweighted prior. If silence
is independent of the state, every deficiency is multiplied by
its probability.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

variable {Θ Y Z A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

theorem optimum_prod_disclosure (K : Channel Θ Y ℝ) (s : Θ → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (u : Θ → A → ℝ) :
    (K.prod (disclosure s hs)).optimum u =
      K.optimum (fun i a => s i * u i a) + ∑ i, (1 - s i) * finMax (u i) := by
  have he (y : Y) (i : Θ) (a : A) :
      (∑ j, K j y * disclosure s hs j (some i) * u j a) = K i y * (1 - s i) * u i a := by
    simp [mul_ite, ite_mul]
  have hm (y : Y) (i : Θ) :
      (finMax fun a => K i y * (1 - s i) * u i a) = K i y * ((1 - s i) * finMax (u i)) := by
    rw [finMax_mul_nonneg (mul_nonneg ((K i).nonneg y) (sub_nonneg.mpr (hs i).2)), mul_assoc]
  rw [optimum_sum, optimum_sum, Fintype.sum_prod_type]
  simp only [prod_apply, Fintype.sum_option, he, hm, disclosure_none, Finset.sum_add_distrib]
  congr 1
  · simp only [mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, (K i).sum_eq_one, one_mul]

def supplement (K : Channel Θ Y ℝ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :=
  K.prod (disclosure (fun _ => a) (fun _ => ha))

theorem supplement_value (K : Channel Θ Y ℝ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) :
    (K.supplement ha).bayesValue π u =
      a * K.bayesValue π u + ∑ i, (1 - a) * finMax (weighted π u i) := by
  rw [bayesValue, supplement, optimum_prod_disclosure, bayesValue, optimum_sum, optimum_sum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mul_left_comm (K _ _) a, ← Finset.mul_sum, finMax_mul_nonneg ha.1]

theorem supplement_deficiency [Nonempty Θ] [Nonempty Z] (K : Channel Θ Y ℝ)
    (L : Channel Θ Z ℝ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (K.supplement ha).deficiency (L.supplement ha) = a * K.deficiency L := by
  apply le_antisymm
  · obtain ⟨π, w, hw, he⟩ := (worst_problem (K.supplement ha) (L.supplement ha)).1
    rw [he, supplement_value, supplement_value, add_sub_add_right_eq_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add'.mpr ((best_simulation K L).1.bayes deficiency_nonneg π hw)) ha.1
  obtain ⟨π, w, hw, he⟩ := (worst_problem K L).1
  have hb := (best_simulation (K.supplement ha) (L.supplement ha)).1.bayes
    deficiency_nonneg π hw
  rw [supplement_value, supplement_value] at hb
  rw [he, mul_sub]
  linarith only [hb]

namespace TwoState

theorem supplement_risk (K : Channel Bool Y ℝ) {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    risk (K.supplement ha) 1 t = a * risk K 1 t := by
  rw [risk, risk, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h₁ := mul_nonneg (mul_nonneg ((K false).nonneg y) (sub_nonneg.mpr ha.2)) ht.1
  have h₂ := mul_nonneg (mul_nonneg ((K true).nonneg y) (sub_nonneg.mpr ha.2))
    (sub_nonneg.mpr ht.2)
  rw [mul_assoc] at h₁ h₂
  simp [supplement, Fintype.sum_option, min_eq_left h₂, min_eq_right h₁,
    mul_min_of_nonneg _ _ ha.1, mul_left_comm a, mul_assoc]

theorem fair_risk (K : Channel Bool Y ℝ) :
    risk K 1 (1 / 2) = (1 - tvDist (K false) (K true)) / 2 := by
  rw [← sum_min_eq_one_sub_tvDist, risk, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  norm_num [mul_one_div, min_div_div_right]

end TwoState
end Rati.Learning.Channel
