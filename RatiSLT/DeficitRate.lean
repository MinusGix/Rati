/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeEntropyBudget
import RatiSLT.ProtectedRate

/-! # The effective rate of the lower endpoint of a forward KL ball

The saving required to fit the budget can be zero. Above
the decision cutoff the outer and inner bounds on the minimum
mass differ by at most a constant times the logarithmic scale.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
variable {p q x y a t r : ℝ}
open Switch
variable {T X R : ℕ → ℝ} {u v z b : ℝ}

def cutoffSlope (u t : ℝ) := max u 1 * t

theorem deficit_nonneg (p r : ℝ) : 0 ≤ deficit p r := le_max_right _ _

theorem deficit_le (hp : p ∈ Ioo (0 : ℝ) 1) (hh : p ≤ 1 / 2) (hr : 0 ≤ r) :
    deficit p r ≤ 2 * p :=
  max_le ((sub_le_self _ hr).trans (zero_cost hp hh).2) (mul_nonneg zero_le_two hp.1.le)

theorem lower_deficit (ha : 1 ≤ a) : lowerBound p r a ≤ deficit p r := by
  rw [lowerBound, max_le_iff, div_le_iff₀ (zero_lt_one.trans_le ha)]
  exact ⟨(sub_le_self _ (exp_pos _).le).trans
    (le_mul_of_one_le_right (deficit_nonneg _ _) ha), deficit_nonneg _ _⟩

theorem deficit_lower (ht : 1 ≤ t) (p r u : ℝ) :
    max (deficit p r) (exp (-u * t)) ≤
      (1 + cutoffSlope u t) * max (lowerBound p r (cutoffSlope u t)) (exp (-u * t)) := by
  let a := cutoffSlope u t
  let y := max (lowerBound p r a) (exp (-u * t))
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le (le_max_right _ _) ht
  have he : exp (-a) ≤ y := by
    refine le_max_of_le_right (exp_le_exp.mpr ?_)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans ht))
  have hu : (deficit p r - exp (-a)) / a ≤ y :=
    (le_max_left _ 0).trans (le_max_left _ _)
  rw [div_le_iff₀ (zero_lt_one.trans_le ha)] at hu
  change max _ _ ≤ (1 + a) * y
  have hh : exp (-u * t) ≤ y := le_max_right _ _
  exact max_le (by linarith only [he, hu]) (hh.trans
    (le_mul_of_one_le_left ((exp_pos _).le.trans hh) (by linarith)))

theorem lower_rate (ht : Tendsto T atTop atTop)
    (h : ProtectedRate T (fun n => deficit (X n) (R n)) u v) :
    ProtectedRate T (fun n => lowerBound (X n) (R n) (cutoffSlope u (T n))) u v := by
  have hs := (LogRate.scale ht).mul_fixed ht (show 0 < max u 1 from lt_max_of_lt_right one_pos)
  have hh := (LogRate.fixed ht one_pos).add hs ht
  rw [max_self] at hh
  refine h.smaller ht hh ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  exact ⟨lower_deficit (one_le_mul_of_one_le_of_one_le (le_max_right _ _) hn),
    deficit_lower hn _ _ _⟩

theorem reduce_rate (ht : Tendsto T atTop atTop)
    (hp : ∀ᶠ n in atTop, X n ∈ Ioo (0 : ℝ) 1 ∧ X n ≤ 1 / 2) (hr : ∀ᶠ n in atTop, 0 ≤ R n)
    (h : ProtectedRate T (fun n => deficit (X n) (R n)) u v) :
    ProtectedRate T (fun n => min (X n) (deficit (X n) (R n))) u v := by
  refine h.constant_factor ht (by norm_num : (1 : ℝ) ≤ 2) ?_
  filter_upwards [hp, hr] with n hn he
  refine ⟨min_le_right _ _, ?_⟩
  rw [mul_min_of_nonneg _ _ zero_le_two]
  exact le_min (deficit_le hn.1 hn.2 he) (by linarith [deficit_nonneg (X n) (R n)])

end Rati.SLT.BinaryEntropy
