/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignDiscount
import RatiSLTExamples.FullPriceRisk

/-! # A single informative sign has strictly positive decision value

Characterize strict improvement at each horizon. For moving prices
the gain persists on every bounded range of price ratios, even if
later data contribute no further information.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Real Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {i : ℕ}

def priceRatio (c : ℝ) := max c c⁻¹

theorem one_le_priceRatio (hc : 0 < c) : 1 ≤ priceRatio c := by
  rcases le_total 1 c with h | h
  · exact h.trans (le_max_left _ _)
  exact (one_le_inv₀ hc).mpr h |>.trans (le_max_right _ _)

theorem relative_ratio (S : Schedule) (n : ℕ) (hc : 0 < c) :
    relative S n c = relative S n (priceRatio c) := by
  unfold priceRatio
  rcases le_total c c⁻¹ with h | h
  · rw [max_eq_right h]
    exact reflected_relative S n hc
  rw [max_eq_left h]

def gainFactor (d : ℝ) := tanh |d| / (1 + 2 * |d|)

theorem gainFactor_pos {d : ℝ} (hd : d ≠ 0) : 0 < gainFactor d := by
  rw [gainFactor, tanh_eq_sinh_div_cosh]
  exact div_pos (div_pos (sinh_pos_iff.mpr (abs_pos.mpr hd)) (cosh_pos _)) (by positivity)

theorem sign_gain (hi : i < n) (hm : 0 < S.m i) (hN : 0 < S.N i) (hc : 0 < c) :
    relative S n c ≤ 1 - gainFactor (S.d i) / priceRatio c := by
  rw [relative_ratio S n hc]
  exact early_gain hi hm hN (one_le_priceRatio hc)

theorem no_sign_risk (hc : 0 < c)
    (hu : ¬ ∃ i < n, 0 < S.m i ∧ 0 < S.N i ∧ S.d i ≠ 0) :
    relative S n c = 1 := by
  have hd (μ ν) : S.contrast n μ ν = 0 := by
    rw [Schedule.contrast_range]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases Nat.eq_zero_or_pos (S.m i) with hm | hm
    · rw [hm, recordContrast_empty, mul_zero]
    rcases Nat.eq_zero_or_pos (S.N i) with hn | hn
    · rw [hn, Nat.cast_zero, zero_mul]
    have he : S.d i = 0 := by_contra fun h => hu ⟨i, Finset.mem_range.mp hi, hm, hn, h⟩
    rw [he, recordContrast_zero, mul_zero]
  have ht (μ ν) : tvDist (S.pooled n μ) (S.pooled n ν) = 0 := by
    have hh := S.tv_contrast n μ ν
    rw [hd] at hh
    nlinarith only [hh]
  have hh := baseline_le_risk S n hc
  rw [ht, sub_zero, mul_one] at hh
  exact le_antisymm (relative_mem S n hc).2 ((one_le_div (baseline_pos hc)).mpr hh)

theorem sign_value_iff (S : Schedule) (n : ℕ) (hc : 0 < c) :
    relative S n c < 1 ↔ ∃ i < n, 0 < S.m i ∧ 0 < S.N i ∧ S.d i ≠ 0 := by
  constructor
  · exact fun h => by_contra fun hu => h.ne (no_sign_risk hc hu)
  rintro ⟨i, hi, hm, hN, hd⟩
  exact (sign_gain hi hm hN hc).trans_lt
    (sub_lt_self _ (div_pos (gainFactor_pos hd) (zero_lt_one.trans_le (one_le_priceRatio hc))))

theorem full_requires_extreme (hs : ∃ i, 0 < S.m i ∧ 0 < S.N i ∧ S.d i ≠ 0)
    (hc : ∀ᶠ n in atTop, 0 < C n) (hr : Tendsto (fun n => relative S n (C n)) atTop (𝓝 1)) :
    Tendsto (fun n => priceRatio (C n)) atTop atTop := by
  obtain ⟨i, hm, hN, hd⟩ := hs
  apply tendsto_atTop.2
  intro b
  have ht : 0 < max 1 b := zero_lt_one.trans_le (le_max_left _ _)
  have ha := gainFactor_pos hd
  have hh := sub_lt_self (1 : ℝ) (div_pos ha ht)
  filter_upwards [hc, eventually_gt_atTop i, hr.eventually (lt_mem_nhds hh)] with n hn hi hr'
  have hp := zero_lt_one.trans_le (one_le_priceRatio hn)
  by_contra! hn'
  have hl := div_le_div_of_nonneg_left ha.le hp (hn'.le.trans (le_max_right 1 b))
  linarith only [hr', hl, sign_gain hi hm hN hn]

theorem full_value_loss (hi : BoundedInfo S) (hm : ∀ i, 2 ≤ S.m i)
    (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2)
    (hs : ∃ i, 0 < S.m i ∧ 0 < S.N i ∧ S.d i ≠ 0) (hc : ∀ᶠ n in atTop, 0 < C n) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 1) ↔
      Tendsto (fun n => priceRatio (C n) * S.orderScale 2 n) atTop atTop := by
  have he : (fun n => relative S n (C n)) =ᶠ[atTop] fun n => relative S n (priceRatio (C n)) :=
    hc.mono fun n hn => relative_ratio S n hn
  constructor
  · intro hr
    exact (expensive_full_iff hi hm h₁ h₂ (full_requires_extreme hs hc hr)).mp (hr.congr' he)
  intro hg
  have ht : Tendsto (fun n => priceRatio (C n)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hg
    filter_upwards [hc] with n hn
    exact mul_le_of_le_one_right (zero_le_one.trans (one_le_priceRatio hn))
      (S.orderScale_le _ _)
  exact ((expensive_full_iff hi hm h₁ h₂ ht).mpr hg).congr' he.symm

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
