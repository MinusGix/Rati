/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FisherPrices
import RatiSLT.CrossoverMargin

/-! # Two-sided control of price in the transition window

Use fixed multiples of the exposure scale. No monotonicity
of the changing price is assumed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}

def InWindow (S : Schedule) (C : ℕ → ℝ) : Prop :=
  ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
    C n ∈ Icc (a * windowScale (S.exposure n)) (b * windowScale (S.exposure n))

theorem InWindow.grows (h : InWindow S C) (hs : Pooled S 1) : Tendsto C atTop atTop := by
  obtain ⟨a, ha, _, _, hh⟩ := h
  exact tendsto_atTop_mono' _ (hh.mono fun _ h => h.1)
    ((windowScale_grows.comp hs.exposure).const_mul_atTop ha)

theorem window_unit (hp : p.val < 1) (hb : 1 < B) (hc : 1 ≤ c)
    (hw : c ∈ Icc (a * windowScale B) (b * windowScale B)) :
    switchUnit p B c ∈ Icc ((1 - p.val) * a * windowRate B)
      ((1 - p.val) * (2 * b) * windowRate B) := by
  have h := sub_pos.mpr hp
  have hB : 0 < B := zero_lt_one.trans hb
  unfold switchUnit windowRate
  rw [← mul_div_assoc, ← mul_div_assoc, mul_assoc (1 - p.val) a,
    mul_assoc (1 - p.val) (2 * b)]
  constructor
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hw.1.trans (le_add_of_nonneg_left zero_le_one)) h.le) hB.le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith only [hw.2, hc]) h.le) hB.le

theorem InWindow.unit_rate (hw : InWindow S C) (hs : Pooled S 1) (hp : p.val < 1) :
    (fun n => switchUnit p (S.exposure n) (C n)) =Θ[atTop]
      fun n => windowRate (S.exposure n) := by
  have hc := (hw.grows hs).eventually (eventually_ge_atTop 1)
  obtain ⟨a, ha, b, _, he⟩ := hw
  have hb := hs.exposure.eventually (eventually_gt_atTop 1)
  refine Spike.order_of_bounds (b := (1 - p.val) * (2 * b)) (mul_pos (sub_pos.mpr hp) ha)
    (hb.mono fun _ h => windowRate_pos h) ?_
  filter_upwards [he, hb, hc] with n h h₁ h₂ using window_unit hp h₁ h₂ h

theorem fisher_root (S : Schedule) (n : ℕ) (hc : 0 ≤ c) :
    √(2 * fisherKL S n c) = √(S.contaminationFisher n) / (1 + c) := by
  rw [fisherKL, show ∀ x y : ℝ, 2 * (x ^ 2 / 2 * y) = x ^ 2 * y by intros; ring,
    sqrt_mul (sq_nonneg _), sqrt_sq (switch_mem hc).1, switchPoint, div_eq_inv_mul]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
