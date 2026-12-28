/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalLimit

/-! # Latent Bayes factor and reward cost on individual records -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}
variable {α : Type*} {L : Filter α} {n : α → ℕ} {a : (i : α) → Fin (n i) → Bool} {z : ℝ}

theorem direct_zero (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z)) :
    Tendsto (fun i => ProductModel.directCost (likelihood (D (n i)) (a i))) L (𝓝 0) := by
  refine ((square_tendsto hd ht hz).div_atTop (time_top ht)).congr fun i => ?_
  rw [mul_div_cancel_left₀ _ (time_pos _).ne']

theorem factor_upper {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, |d i| ≤ 1)
    (ht : 1 ≤ strength d) (a : ι → Bool) :
    ProductModel.factor (likelihood d a) ≤ Real.log (time d) / 2 + Real.exp (1/2) := by
  have hc := ProductModel.direct_pos (continuous_likelihood d a) (likelihood_pos d a)
  rw [ProductModel.factor, div_le_iff₀ hc]
  refine (ProductModel.probe_upper hd ht _).trans (mul_le_mul_of_nonneg_right ?_ hc.le)
  exact add_le_add (div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le ht) (le_add_of_nonneg_left zero_le_two))
    zero_le_two) le_rfl

theorem factor_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z)) :
    Tendsto (fun i => 2 * ProductModel.factor (likelihood (D (n i)) (a i)) /
      Real.log (time (D (n i)))) L (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp (time_top ht)
  have he := ((square_tendsto hd ht hz).div_atTop hl).const_sub 1
  have hu := ((tendsto_const_nhds (x := 2 * Real.exp (1 / 2))).div_atTop hl).const_add 1
  rw [sub_zero] at he
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he hu ?_ ?_
  · filter_upwards [(time_top ht).eventually (eventually_gt_atTop 1)] with i hi
    have hf := ProductModel.factor_lower (continuous_likelihood _ (a i))
      (likelihood_pos (D (n i)) _) hi.le
    rw [Function.comp_apply, one_sub_div (Real.log_pos hi).ne', div_le_div_iff_of_pos_right
      (Real.log_pos hi)]
    exact hf
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    (time_top ht).eventually (eventually_gt_atTop 1)] with i hi hp
  rw [Function.comp_apply, one_add_div (Real.log_pos hp).ne',
    div_le_div_iff_of_pos_right (Real.log_pos hp)]
  linarith only [factor_upper (hd _) hi (a i)]

theorem latent_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z)) :
    Tendsto (fun i => Real.log (time (D (n i))) *
      ProductModel.latentCost (likelihood (D (n i)) (a i))) L (𝓝 1) := by
  have he := ((direct_zero hd ht hz).const_sub 1).div (factor_tendsto hd ht hz) one_ne_zero
  rw [sub_zero, div_one] at he
  refine he.congr fun i => ?_
  have hc := continuous_likelihood (D (n i)) (a i)
  have hp := likelihood_pos (D (n i)) (a i)
  rw [Pi.div_apply, ← ProductModel.factor_identity hc hp, div_div_eq_mul_div]
  have := ProductModel.factor_pos hc hp
  field_simp

/-- Contrast with the random limiting multiple in the direct model. -/
theorem latent_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    TendstoInMeasure P (fun n ω => Real.log (time (D n)) *
      ProductModel.latentCost (likelihood (D n) (fun i => Y n i ω))) atTop (fun _ => 1) := by
  refine highProbability.constant.mpr ((tight hx).tendsto fun z => ?_)
  exact latent_tendsto hd (n := Prod.fst) (a := fun i j => Y i.1 j i.2)
    (ht.comp (atStatistic.fst P _ _ _)) (atStatistic.stat P _ (statistic D Y) _)

theorem direct_limit_square (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    TendstoInDistribution (fun n ω => time (D n) *
      ProductModel.directCost (likelihood (D n) (fun i => Y n i ω)))
      atTop (fun z => 1 + z ^ 2) (fun _ => P) (gaussianReal 0 1) := by
  have he := direct_limit hx hd ht (g := fun u => u ^ 2) (by fun_prop)
    (fun u => by rw [abs_of_nonneg (sq_nonneg _)]; exact le_add_of_nonneg_left zero_le_one)
  simp_rw [statistic, square_eq, normal_second] at he
  exact he

end Rati.SLT.DiscountProbe.Local
