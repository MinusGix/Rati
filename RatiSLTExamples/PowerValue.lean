/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriceTransition
import RatiSLTExamples.PriceExponent

/-! # Both limits of prediction risk under power-law mismatch

A single rate computed from the price and the first two orders
governs the two extreme outcomes. When that rate stays bounded
above and away from zero, so does the value of the records.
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
variable {δ γ p : ℝ} {F : ℕ → ℝ}
open ModelEffect Rati.Math
variable {a b : ℝ}

theorem PowerPanels.some_sign (h : PowerPanels S α β) (hm : ∀ i, 1 ≤ S.m i) :
    ∃ i, 0 < S.m i ∧ 0 < S.N i ∧ S.d i ≠ 0 := by
  refine ⟨0, hm 0, ?_, abs_pos.mp ?_⟩
  · obtain ⟨L, _, hL⟩ := h.growth
    have hh := (hL 0).1
    by_contra! hn
    norm_num [Nat.eq_zero_of_le_zero hn] at hh
  rw [h.input]
  exact (decay_mem h.decay_pos _).1

theorem PowerPanels.value_loss (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : ∀ᶠ n in atTop, 0 < C n) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 1) ↔
      Tendsto (fun n => priceRatio (C n) * precisionRate (1 + β - 4 * α) n) atTop atTop := by
  obtain ⟨h₁, h₂⟩ := h.paired_precision hm
  have hs := h.some_sign fun i => le_trans (by decide) (hm i)
  rw [full_value_loss h.bounded_info hm h₁ h₂ hs hc]
  have ht := (isTheta_refl (fun n => priceRatio (C n)) atTop).mul (h.spread_scale hm)
  have he : (fun n => ‖priceRatio (C n) * S.orderScale 2 n‖) =ᶠ[atTop]
      fun n => priceRatio (C n) * S.orderScale 2 n :=
    hc.mono fun n hn => Real.norm_of_nonneg
      (mul_nonneg (zero_le_one.trans (one_le_priceRatio hn)) (S.orderScale_pos _ _).le)
  have he' : (fun n => ‖priceRatio (C n) * precisionRate (1 + β - 4 * α) n‖) =ᶠ[atTop]
      fun n => priceRatio (C n) * precisionRate (1 + β - 4 * α) n :=
    hc.mono fun n hn => Real.norm_of_nonneg
      (mul_nonneg (zero_le_one.trans (one_le_priceRatio hn)) (precisionRate_nonneg _ _))
  rw [← tendsto_congr' he, ← tendsto_congr' he']
  exact ht.tendsto_norm_atTop_iff

def priceScale (α β c : ℝ) (n : ℕ) :=
  uncappedRate c (precisionRate (1 + β - 2 * α) n) (precisionRate (1 + β - 4 * α) n)

theorem PowerPanels.price_transition (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : ∀ᶠ n in atTop, 0 < C n) :
    Transition atTop (fun n => relative S n (C n)) (fun n => priceScale α β (C n) n) := by
  have hn (γ) : ∀ᶠ n in atTop, precisionRate γ n ∈ Icc (0 : ℝ) 1 :=
    (precisionRate_small γ).mono fun _ hn => ⟨hn.1.le, hn.2⟩
  exact ⟨(h.relative_price hm hc).tendsto_zero_iff.trans (tendsto_min_zero_iff one_pos),
    (h.value_loss hm hc).trans (uncapped_diverges hc (hn _) (hn _)).symm⟩

theorem PowerPanels.price_interior (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : ∀ᶠ n in atTop, 0 < C n) (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ᶠ n in atTop, priceScale α β (C n) n ∈ Icc a b) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, relative S n (C n) ∈ Icc ε (1 - ε) := by
  obtain ⟨h₁, h₂⟩ := h.paired_precision hm
  have hs := h.some_sign fun i => le_trans (by decide) (hm i)
  obtain ⟨L, hL, hl⟩ := (h.spread_scale hm).1.exists_pos
  rw [isBigOWith_iff] at hl
  have hh : ∀ᶠ n in atTop, priceRatio (C n) * S.orderScale 2 n ≤ L * (1 + 4 * b) := by
    filter_upwards [hc, hu, hl, precisionRate_small (1 + β - 2 * α),
      precisionRate_small (1 + β - 4 * α)] with n hn ht he ha' hb'
    rw [Real.norm_of_nonneg (S.orderScale_pos _ _).le, Real.norm_of_nonneg hb'.1.le] at he
    have hp := (uncapped_compare hn ⟨ha'.1.le, ha'.2⟩ ⟨hb'.1.le, hb'.2⟩).2
    apply (mul_le_mul_of_nonneg_left he (zero_le_one.trans (one_le_priceRatio hn))).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hp.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) _)) hL.le
  obtain ⟨t, ht, hv⟩ := value_at_boundary h₁ h₂ hs hc (by positivity : 0 < L * (1 + 4 * b)) hh
  obtain ⟨K, hK, hk⟩ := (h.relative_price hm hc).2.exists_pos
  rw [isBigOWith_iff] at hk
  refine ⟨min (min 1 a / K) t, by positivity, ?_⟩
  filter_upwards [hc, hu, hv, hk] with n hn hu' hv' hk'
  rw [Real.norm_of_nonneg (relative_mem _ _ hn).1,
    Real.norm_of_nonneg (priceRate_nonneg _ (precisionRate_nonneg _ _)
      (precisionRate_nonneg _ _))] at hk'
  refine ⟨(min_le_left _ _).trans ?_, hv'.trans (sub_le_sub_left (min_le_right _ _) _)⟩
  rw [div_le_iff₀ hK, mul_comm]
  exact (min_le_min le_rfl hu'.1).trans hk'

end Rati.SLT.DiscountProbe.FreshPanel
