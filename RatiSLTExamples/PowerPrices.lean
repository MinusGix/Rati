/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriceLimits
import RatiSLTExamples.PowerPrecisionLimits

/-! # Learning with any sequence of positive prices under power-law decay

Assume at least two signs per person. Both the number of people
and the prices may grow. The price can also tend to zero or
alternate between the two extremes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
open Asymptotics SignPrediction
variable {α β : ℝ} {C : ℕ → ℝ}

theorem PowerPanels.bounded_info (h : PowerPanels S α β) : BoundedInfo S := by
  obtain ⟨M, hM⟩ := h.bounded
  refine ⟨M, fun i => ?_⟩
  have hh : (S.d i) ^ 2 ≤ 1 := by
    rw [← sq_abs, h.input]
    have hl := decay_mem h.decay_pos i
    exact (pow_le_one₀ hl.1.le hl.2)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hh).trans (by exact_mod_cast hM i)

theorem PowerPanels.paired_precision (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i) :
    OrderPrecision S 1 ∧ OrderPrecision S 2 :=
  ⟨h.precision (by decide) (fun i => (width_le_two _).trans (hm i)),
    h.precision (by decide) (fun i => (width_le_two _).trans (hm i))⟩

theorem PowerPanels.spread_scale (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i) :
    S.orderScale 2 =Θ[atTop] precisionRate (1 + β - 4 * α) := by
  have he : 2 * α * (2 : ℕ) = 4 * α := by push_cast; ring
  simpa only [he] using h.scale_rate (k := 2) (fun i => (width_le_two _).trans (hm i))

theorem PowerPanels.relative_price (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : ∀ᶠ n in atTop, 0 < C n) :
    (fun n => relative S n (C n)) =Θ[atTop] fun n =>
      priceRate (C n) (precisionRate (1 + β - 2 * α) n) (precisionRate (1 + β - 4 * α) n) := by
  obtain ⟨h₁, h₂⟩ := h.paired_precision hm
  have ha : S.orderScale 1 =Θ[atTop] precisionRate (1 + β - 2 * α) := by
    simpa only [Nat.cast_one, mul_one] using h.scale_rate (k := 1)
      (fun i => (width_le_two _).trans (hm i))
  exact (relative_price_rate h.bounded_info h₁ h₂ hc).trans
    (priceRate_theta ha (h.spread_scale hm)
      (.of_forall fun n => (S.orderScale_pos 1 n).le)
      (.of_forall fun n => (S.orderScale_pos 2 n).le)
      (.of_forall (precisionRate_nonneg _)) (.of_forall (precisionRate_nonneg _)) C)

theorem PowerPanels.any_price (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : ∀ᶠ n in atTop, 0 < C n) :
    (fun n => SignPrediction.risk S n (C n)) =Θ[atTop] fun n => baseline (C n) *
      priceRate (C n) (precisionRate (1 + β - 2 * α) n) (precisionRate (1 + β - 4 * α) n) :=
  absolute_of_relative hc (h.relative_price hm hc)

theorem PowerPanels.relative_zero (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : ∀ᶠ n in atTop, 0 < C n) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 0) ↔
      2 * α ≤ 1 + β ∧
      Tendsto (fun n => |C n - (C n)⁻¹| * precisionRate (1 + β - 4 * α) n) atTop (𝓝 0) := by
  rw [(h.relative_price hm hc).tendsto_zero_iff,
    priceRate_zero_iff (.of_forall (precisionRate_nonneg _)) (.of_forall (precisionRate_nonneg _)),
    precisionRate_vanishes, sub_nonneg]

theorem PowerPanels.expensive (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 0) ↔
      Tendsto (fun n => C n * precisionRate (1 + β - 4 * α) n) atTop (𝓝 0) := by
  obtain ⟨h₁, h₂⟩ := h.paired_precision hm
  rw [high_price_vanishes h.bounded_info h₁ h₂ hc,
    ((isTheta_refl C atTop).mul (h.spread_scale hm)).tendsto_zero_iff]

theorem PowerPanels.cheap (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : Tendsto C atTop (𝓝[>] 0)) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 0) ↔
      Tendsto (fun n => precisionRate (1 + β - 4 * α) n / C n) atTop (𝓝 0) := by
  obtain ⟨h₁, h₂⟩ := h.paired_precision hm
  rw [low_price_vanishes h.bounded_info h₁ h₂ hc,
    ((h.spread_scale hm).div (isTheta_refl C atTop)).tendsto_zero_iff]

end Rati.SLT.DiscountProbe.FreshPanel
