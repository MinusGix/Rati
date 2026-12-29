/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FeedbackSeparation

/-! # The product-law dichotomy at arbitrary half log odds

For deterministic predictions the Hellinger sum is independent of
the sample path. The bounded square-gap criterion need not hold when
the half log odds diverge.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory DiscountProbe DiscountProbe.ProbePlan Set Filter
open scoped ENNReal Topology

variable {x y : ℕ → ℝ}

theorem fixed_one (x : ℕ → ℝ) : (fixed x).actionLaw 1 = streamLaw x := by
  simp only [fixed_actionLaw, mul_one]

theorem fixed_hellinger (x y : ℕ → ℝ) (s : Stream) :
    (fixed x).hellinger 1 (fixed y) 1 coord s =
      fun i => Hellinger.gap (choice (x i)) (choice (y i)) := by
  funext i
  simp only [hellinger, prediction, fixed, mul_one]

theorem stream_ac_hellinger_iff :
    streamLaw x ≪ streamLaw y ↔
      Summable (fun i => Hellinger.gap (choice (x i)) (choice (y i))) := by
  rw [← fixed_one, ← fixed_one y, actionLaw_ac_iff]
  simp only [fixed_hellinger]
  exact ⟨fun h => h.exists.choose_spec, fun h => ae_of_all _ fun _ => h⟩

theorem stream_singular_hellinger_iff :
    streamLaw x ⟂ₘ streamLaw y ↔
      ¬ Summable (fun i => Hellinger.gap (choice (x i)) (choice (y i))) := by
  rw [← fixed_one, ← fixed_one y, actionLaw_singular_iff]
  simp only [fixed_hellinger]
  exact ⟨fun h => h.exists.choose_spec, fun h => ae_of_all _ fun _ => h⟩

theorem stream_dichotomy (x y : ℕ → ℝ) :
    (streamLaw x ≪ streamLaw y ∧ streamLaw y ≪ streamLaw x) ∨ streamLaw x ⟂ₘ streamLaw y := by
  rw [stream_ac_hellinger_iff, stream_ac_hellinger_iff, stream_singular_hellinger_iff]
  simp_rw [Hellinger.gap_comm (choice (y _)) (choice (x _))]
  rw [and_self]
  exact em _

theorem stream_ac_sq_iff {B : ℝ} (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ B) :
    streamLaw x ≪ streamLaw y ↔ Summable (fun i => (y i - x i) ^ 2) := by
  rw [stream_ac_hellinger_iff]
  exact ⟨fun h => (h.mul_left (8 * Real.cosh B ^ 2 * (1 + B ^ 2 / 2))).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun i => hellinger_lower (hx i) (hy i)),
    fun h => (h.div_const 8).of_nonneg_of_le
      (fun _ => Hellinger.gap_nonneg _ _) (fun i => hellinger_upper _ _)⟩

theorem stream_singular_sq_iff {B : ℝ} (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ B) :
    streamLaw x ⟂ₘ streamLaw y ↔ ¬ Summable (fun i => (y i - x i) ^ 2) := by
  rw [← stream_ac_sq_iff hx hy, stream_ac_hellinger_iff, stream_singular_hellinger_iff]

theorem summable_errors_ac (hx : Summable (fun i => choice (x i) false))
    (hy : Summable (fun i => choice (y i) false)) : streamLaw x ≪ streamLaw y := by
  rw [stream_ac_hellinger_iff]
  refine (hx.add hy).of_nonneg_of_le (fun _ => Hellinger.gap_nonneg _ _) fun i => ?_
  have hx' := (choice (x i)).sum_eq_one
  have hy' := (choice (y i)).sum_eq_one
  rw [Fintype.sum_bool] at hx' hy'
  have ha : 0 ≤ 1 - choice (x i) true := by linarith [(choice (x i)).nonneg false]
  have hb : 0 ≤ 1 - choice (y i) true := by linarith [(choice (y i)).nonneg false]
  have hc := (choice (x i)).nonneg true
  have hd := (choice (y i)).nonneg true
  have h : choice (x i) true * choice (y i) true ≤
      √(choice (x i) true * choice (y i) true) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_of_le_one_right (mul_nonneg hc hd)
      ((mul_le_of_le_one_left hd (sub_nonneg.mp ha)).trans (sub_nonneg.mp hb))
  simp only [Hellinger.gap, bhattacharyya, Fintype.sum_bool]
  linarith only [hx', hy', h, mul_nonneg ha hb,
    Real.sqrt_nonneg (choice (x i) false * choice (y i) false)]

end Rati.SLT.BinaryEvidence
