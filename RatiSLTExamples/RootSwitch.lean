/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FastSwitch

/-! # A shrinking atom at the square-root price

Put T = sqrt(B). For p at most one half, the multiplicative
penalty compared with the slab is of order 1 + log(1 + p T).
No monotonicity or power law in p is needed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {p : unitInterval} {a b : ℝ}

theorem switch_log_compare (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : a ≤ 2 * b) :
    log (1 + a) ≤ 2 * log (1 + b) := by
  have he : 1 + a ≤ (1 + b) * (1 + b) := by nlinarith [sq_nonneg b]
  have hu := log_le_log (by positivity) he
  rwa [log_mul (by positivity) (by positivity), ← two_mul] at hu

theorem root_switch_bounds (ha : 2 ≤ a) (hp : p.val ≤ 1 / 2) :
    1 / 8 * ((1 + log (1 + p.val * a)) / a) ≤ switchEnvelope p (a ^ 2) a 0 ∧
    switchEnvelope p (a ^ 2) a 0 ≤ 4 * ((1 + log (1 + p.val * a)) / a) := by
  let s := switchUnit p (a ^ 2) a
  let M := switchDistance (a ^ 2) a
  let U := switchLog p (a ^ 2) a
  let L := log (1 + p.val * a)
  have ha' := zero_lt_two.trans_le ha
  have hp' := p.property.1
  have hlo : 1 / (2 * a) ≤ s := by
    unfold s switchUnit
    field_simp
    nlinarith
  have hhi : s ≤ 2 / a := by
    unfold s switchUnit
    field_simp
    nlinarith
  have hs := lt_of_lt_of_le (by positivity) hlo
  have hx : p.val / s ≤ 2 * (p.val * a) := by
    refine (div_le_div_of_nonneg_left hp' (by positivity) hlo).trans_eq ?_
    field_simp
  have hy : p.val * a ≤ 2 * (p.val / s) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hp' hs hhi) zero_le_two)
    exact le_of_eq (by field_simp)
  have hM : M ∈ Icc (1 / 4 : ℝ) 1 := by
    unfold M switchDistance switchPoint
    constructor <;> field_simp <;> nlinarith
  have hU : U ∈ Icc (0 : ℝ) (a ^ 2) := by
    refine ⟨switchLog_nonneg _ (sq_nonneg a) ha'.le, ?_⟩
    change log (1 + p.val / s) ≤ _
    exact (log_le_sub_one_of_pos (by positivity)).trans (by nlinarith)
  have hL : 0 ≤ L := log_nonneg (le_add_of_nonneg_right (by positivity))
  have h₁ : L ≤ 2 * U := switch_log_compare (by positivity) (by positivity) hy
  have h₂ : U ≤ 2 * L := switch_log_compare (by positivity) (by positivity) hx
  change 1 / 8 * ((1 + L) / a) ≤ s * Switch.envelope (a ^ 2) M U 0 ∧
    s * Switch.envelope (a ^ 2) M U 0 ≤ 4 * ((1 + L) / a)
  rw [Switch.envelope, min_eq_left hM.2, Switch.excess, zero_mul, sub_zero, max_eq_right hU.1,
    min_eq_right hU.2]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hlo (by linarith only [hM.1, hU.1] :
      0 ≤ M + U))
    field_simp
    linarith only [h₁, hM.1, hL]
  refine le_trans (mul_le_mul_of_nonneg_right hhi (by linarith only [hM.1, hU.1] :
      0 ≤ M + U)) ?_
  field_simp
  linarith only [h₂, hM.2]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
