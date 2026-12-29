/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SaturatingPower

/-! # Evidence that remains useful but cannot settle the reward

Distinct rewards with the same nonzero product induce different
experiments. Above the quarter-power threshold their infinite laws
are equivalent. Binary testing has a limiting risk strictly between
zero and one half for the equal prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω} {H : ProbePlan} {s : Stream}
    {p q x y w z : ℝ} {d : ℕ → ℝ}
variable {α : ℝ}

theorem power_equal (ha : 0 < α) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    let H := powerPlan α
    (plan H x y).actionLaw 1 = (plan H z w).actionLaw 1 ↔
      x * y = z * w ∧ x * y * y = z * w * w := by
  intro H
  constructor
  · intro he
    let d (n : ℕ) := decay α (n + 1)
    have ht : Tendsto d atTop (𝓝 0) := power_inputs ha coord (fun _ => false)
    have hb (n : ℕ) : x * y * (1 + w * d n) = z * w * (1 + y * d n) := by
      have hp : 0 < d n := by unfold d decay; positivity
      have hh := actionLaw_eq_logits.mp he n (fun _ => false)
      rw [mul_one, mul_one] at hh
      change x * y * d n / (1 + y * d n) = z * w * d n / (1 + w * d n) at hh
      rw [div_eq_div_iff (by positivity) (by positivity)] at hh
      exact mul_right_cancel₀ hp.ne' (by linear_combination hh)
    have hx := tendsto_nhds_unique
      (((ht.const_mul w).const_add 1).const_mul (x * y))
      ((((ht.const_mul y).const_add 1).const_mul (z * w)).congr (fun n => (hb n).symm))
    simp only [mul_zero, add_zero, mul_one] at hx
    have h₀ : d 0 = 1 := by simp [d, decay]
    have h := hb 0
    rw [h₀, hx] at h
    exact ⟨hx, by rw [hx]; linarith⟩
  rintro ⟨hp, hq⟩
  rw [plan, plan, curve_unique hp hq]

theorem power_risk (ha : 0 < α) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    let H := powerPlan α
    let F := plan H x y
    let G := plan H z w
    let r := F.residualRisk 1 G 1 (1 / 2)
    Tendsto (fun n => Channel.TwoState.risk (F.pairChannel 1 G 1 n) 1 (1 / 2)) atTop (𝓝 r) ∧
      (r = 0 ↔ ¬ sameObservables α x y z w) ∧
      (r = 1 / 2 ↔ x * y = z * w ∧ x * y * y = z * w * w) ∧
      (r ∈ Ioo (0 : ℝ) (1 / 2) ↔ sameObservables α x y z w ∧
        ¬ (x * y = z * w ∧ x * y * y = z * w * w)) := by
  refine ⟨pair_risk_limit _ _ _ _ (by norm_num), ?_, ?_, ?_⟩
  · exact (residualRisk_zero_iff (by norm_num)).trans (power_singular ha)
  · exact fair_residual_eq.trans (power_equal ha hy hw)
  exact fair_residual_interior.trans (and_congr ((not_congr (power_singular ha)).trans not_not)
    (not_congr (power_equal ha hy hw)))

theorem same_product_risk (ha : 1 / 4 < α) (hy : 0 < y) (hw : 0 < w)
    (he : x * y = z * w) (hn : x ≠ z) :
    let H := powerPlan α
    (plan H x y).residualRisk 1 (plan H z w) 1 (1 / 2) ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hp : 0 < α := (by norm_num : (0 : ℝ) < 1 / 4).trans ha
  apply (power_risk (x := x) (z := z) hp hy.le hw.le).2.2.2.mpr
  refine ⟨⟨fun _ => he, fun h => (ha.not_ge h).elim⟩, fun h => hn ?_⟩
  by_cases h₀ : x * y = 0
  · exact (mul_eq_zero.mp h₀).resolve_right hy.ne' |>.trans
      ((mul_eq_zero.mp (he.symm.trans h₀)).resolve_right hw.ne').symm
  have hyw : y = w := mul_left_cancel₀ h₀ (by simpa only [← he] using h.2)
  exact mul_right_cancel₀ hw.ne' (by simpa only [hyw] using he)

end Rati.SLT.DiscountProbe.Saturating
