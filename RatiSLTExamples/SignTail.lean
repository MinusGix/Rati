/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignBalance
import RatiSLTExamples.HistoryFactor

/-!
# A nonasymptotic waiting-time guarantee without a known speed

The error term in the exponent is at most a constant depending
only on the chosen error budget times |x| √(B (1 + log B / 2)).
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SignTest

open BinaryEvidence Waiting SpeedBand

variable {b x δ : ℝ} {n m : ℕ}

private theorem mesh_tail (hx : x ≠ 0) (hx' : |x| ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1 / 2)
    (hn : 1 ≤ n) (hm : m ≤ n) (hl : endpointStrength b n ≤ (m + 1 : ℝ) ^ 4) :
    tail (path x b) (rule δ).answers n ≤ Real.exp
      (|x| * (endpointStrength b n / (m + 1 : ℝ) +
        (m + 1 : ℝ) * -Real.log (budget δ m)) - Waiting.cost (path x b) n) := by
  obtain ⟨k,hk,hg⟩ := mesh_exists hb hb' m
  let t := 1 / (|x| * (m + 1 : ℝ))
  have hp : 0 < |x| := abs_pos.mpr hx
  have ht : 0 < t := by unfold t; positivity
  let v := path x (rate m k)
  have he (a : Row n) (ha : alarm (t • v) (budget δ m) n a) : (rule δ).answers n a := by
    refine answers_of_fires (z := positive x) ⟨m,hm,k,?_⟩
    rw [scale_candidate hx]
    exact ha
  refine (tail_upper v ht (path x b) he).trans (Real.exp_le_exp.mpr ?_)
  let B := endpointStrength b n
  let s := (m + 1 : ℝ)
  have hB : 0 ≤ B := (zero_le_one.trans (endpoint_one hn b))
  have hs : 0 < s := by unfold s; positivity
  have h₁ : t * Waiting.info v n ≤ |x| * (B / s) := by
    rw [show Waiting.info v n = x ^ 2 * endpointStrength (rate m k) n from path_info _ _ _]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (endpoint_anti hk) (sq_nonneg x)) ht.le).trans_eq ?_
    change 1 / (|x| * s) * (x ^ 2 * B) = _
    rw [← sq_abs x]
    field_simp
  have h₂ : Waiting.info (path x b - v) n ≤ |x| * (B / s) := by
    refine (mesh_error hk hg hn ((log_le_endpoint hb' n).trans hl)).trans ?_
    change x ^ 2 * B / s ^ 2 ≤ _
    rw [← sq_abs x, show |x| ^ 2 * B / s ^ 2 = |x| * (B / s) * (|x| / s) by field_simp]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one hs).mpr (hx'.trans (by unfold s; simp)))
  change t * Waiting.info v n / 2 - Real.log (budget δ m) / (1 / (|x| * s)) +
    Waiting.info (path x b - v) n / 2 - _ ≤ |x| * (B / s + s * -Real.log (budget δ m)) - _
  rw [one_div, div_inv_eq_mul]
  linarith only [h₁,h₂]

def factor (δ : ℝ) := 19 + 2 * |Real.log δ|

theorem rule_tail (hδ : 0 < δ) (hx : x ≠ 0) (hx' : |x| ≤ 1) (hb : 0 ≤ b)
    (hb' : b ≤ 1 / 2) (hn : 1 ≤ n) :
    tail (path x b) (rule δ).answers n ≤ Real.exp
      (factor δ * |x| * overhead (endpointStrength b n) - Waiting.cost (path x b) n) := by
  have hB := endpoint_one hn b
  obtain ⟨m,hm,hl,hr,hs,ht⟩ := scale_exists hB (endpoint_size hb n)
  refine (mesh_tail hx hx' hb hb' hn hm hl).trans (Real.exp_le_exp.mpr ?_)
  refine sub_le_sub ?_ le_rfl
  rw [mul_comm (factor δ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hc := mul_le_mul_of_nonneg_left (penalty_budget hδ hB ht)
    (by positivity : 0 ≤ (m + 1 : ℝ))
  have hd := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 9 + |Real.log δ|)
  unfold factor
  linarith only [hd,hc,hr]

end Rati.SLT.DiscountProbe.Ages.SignTest
