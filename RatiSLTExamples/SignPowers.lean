/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignExponent
import RatiSLT.BinaryCurvature

/-!
# Waiting exponents for power laws of vanishing irrationality
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SignTest

open Rati.Learning Classification BinaryEvidence Waiting SpeedBand MeasureTheory Filter
open scoped Topology

variable {b x δ : ℝ}

theorem cost_strength (hx : x ≠ 0) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    Tendsto (fun n => Waiting.cost (path x b) n / endpointStrength b n)
      atTop (𝓝 (x^2 / 2)) := by
  have ht : Tendsto (path x b) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hb).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const x
    rw [zero_mul] at h
    exact h
  have hi : Tendsto (Waiting.info (path x b)) atTop atTop := by
    simp_rw [show Waiting.info (path x b) = _ from funext (path_info x b)]
    exact (endpoint_atTop hb').const_mul_atTop (sq_pos_of_ne_zero hx)
  have he := (Waiting.cost_limit ht hi).mul_const (x^2)
  rw [one_div,inv_mul_eq_div] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  rw [path_info, mul_comm (x^2), ← div_div, div_mul_cancel₀ _ (pow_ne_zero 2 hx)]

theorem harmonic_ratio :
    Tendsto (fun n => (harmonic n : ℝ) / logSize n) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop logSize_atTop
  have he := ht.add_const 1
  rw [zero_add] at he
  have hp := logSize_atTop.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [hp] with n hn
    exact (one_le_div hn).mpr (log_add_one_le_harmonic n)
  filter_upwards [hp] with n hn
  refine (div_le_div_of_nonneg_right (harmonic_upper n) hn.le).trans_eq ?_
  rw [add_div, div_self hn.ne']

theorem critical_cost (hx : x ≠ 0) :
    Tendsto (fun n => Waiting.cost (path x (1 / 2)) n / logSize n)
      atTop (𝓝 (x^2/2)) := by
  have ht := (cost_strength hx (by norm_num : (0 : ℝ) < 1 / 2) le_rfl).mul harmonic_ratio
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hh := zero_lt_one.trans_le (endpoint_one hn (1 / 2))
  rw [endpointStrength,strength_critical_cumulative] at hh ⊢
  exact div_mul_div_cancel₀ hh.ne'

theorem slow_cost (hx : x ≠ 0) (hx' : |x| ≤ 1) (hb : 0 ≤ b) (hb' : b < 1 / 2) :
    Tendsto (fun n => Waiting.cost (path x b) n / logSize n) atTop atTop := by
  have ht := (((tendsto_rpow_atTop (sub_pos.mpr hb')).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const (by norm_num : (0 : ℝ) < 4)
      ).const_mul_atTop (sq_pos_of_ne_zero hx)
  refine tendsto_atTop_mono' _ ?_ (ht.const_mul_atTop curvature_pos)
  filter_upwards [logSize_atTop.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 1] with n hl hn
  have he := cost_ge (path_bound hx' hb) n
  rw [path_info] at he
  have hu : (n : ℝ) ^ (1/2 - b) * (logSize n / 4) ≤ endpointStrength b n :=
    strength_lower hn hl hb'.le
  rw [le_div_iff₀ (by linarith : 0 < logSize n)]
  refine le_trans ?_ he
  simp only [Function.comp_apply, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ curvature_pos.le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact le_trans (le_of_eq (by ring)) hu

variable (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : x ≠ 0) (hx' : |x| ≤ 1)

include hδ hδ' hx hx'

theorem critical_power :
    Tendsto (fun n => surprise (path x (1 / 2)) (rule δ) n / logSize n)
      atTop (𝓝 (x^2/2)) := by
  have ht := (exponent hδ hδ' hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl).mul
    (critical_cost hx)
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [(cost_top hx hx' (by norm_num : (0 : ℝ) ≤ 1/2)
    le_rfl).eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_div_cancel₀ hn.ne'

theorem slow_power (hb : 0 ≤ b) (hb' : b < 1 / 2) :
    Tendsto (fun n => surprise (path x b) (rule δ) n / logSize n) atTop atTop := by
  have ht := (exponent hδ hδ' hx hx' hb hb'.le).pos_mul_atTop zero_lt_one (slow_cost hx hx' hb hb')
  refine ht.congr' ?_
  filter_upwards [(cost_top hx hx' hb hb'.le).eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_div_cancel₀ hn.ne'

end Rati.SLT.DiscountProbe.Ages.SignTest
