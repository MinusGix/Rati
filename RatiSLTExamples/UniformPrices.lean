/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriceScale

/-! # Absolute and relative regret uniformly over all positive prices

The constants are independent of the price. The lower comparison
uses bounded information per person. The upper comparison requires
the schedule to attain the first two moment bounds.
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

theorem price_mean_le (S : Schedule) (n : ℕ) : S.orderScale 1 n ≤ S.orderScale 2 n :=
  S.orderScale_mono (by decide) (fun _ h => le_trans (by decide) h) n

theorem price_risk_nonneg (S : Schedule) (n : ℕ) (hc : 0 < c) : 0 ≤ risk S n c := by
  have hh := (relative_mem S n hc).1
  rw [relative, le_div_iff₀ (baseline_pos hc), zero_mul] at hh
  exact hh

private theorem near_lower :
    ∃ K > (0 : ℝ), ∀ (S : Schedule) n c, 0 < c → imbalance c ≤ 1 / 3 →
    baseline c * priceRate c (S.orderScale 1 n) (S.orderScale 2 n) ≤ K * risk S n c := by
  obtain ⟨a, ha, h₁⟩ := moment_floor (k := 1) one_pos
  obtain ⟨b, hb, h₂⟩ := moment_floor (k := 2) (by decide)
  have ht := lt_min ha hb
  refine ⟨96 / min a b, by positivity, fun S n c hc hf => ?_⟩
  have h : baseline c * priceRate c (S.orderScale 1 n) (S.orderScale 2 n) ≤
      (1 + c) * S.orderScale 1 n + |c - 1| * S.orderScale 2 n :=
    (priceRate_bounds hc (S.orderScale_pos 1 n).le (price_mean_le S n)).1.trans (min_le_right _ _)
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm _ (min a b)]
  apply (mul_le_mul_of_nonneg_left h ht.le).trans
  apply le_trans _ (show uncertainty S n c ≤ 96 * risk S n c by
    linarith only [(risk_bounds S n (balanced_of_small hc hf)).1])
  have h₁' := (mul_le_mul_of_nonneg_right (min_le_left a b)
    (S.orderScale_pos 1 n).le).trans (h₁ S n)
  have h₂' := (mul_le_mul_of_nonneg_right (min_le_right a b)
    (S.orderScale_pos 2 n).le).trans (h₂ S n)
  rw [mul_add, uncertainty, mul_left_comm (min a b), mul_left_comm (min a b)]
  apply add_le_add _ (mul_le_mul_of_nonneg_left h₂' (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left h₁' (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) one_le_two)
      (S.modulus_nonneg _ (continuous_moment _)))

theorem price_floor (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n c, 0 < c →
      baseline c * priceRate c (S.orderScale 1 n) (S.orderScale 2 n) ≤ K * risk S n c := by
  obtain ⟨A, hA, hl⟩ := near_lower
  obtain ⟨B, hB, hh⟩ := far_floor hi
  refine ⟨max A (4 * B), by positivity, fun n c hc => ?_⟩
  have hn := price_risk_nonneg S n hc
  rcases le_total (imbalance c) (1 / 3) with hf | hf
  · exact (hl S n c hc hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  rw [mul_assoc 4]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hh n c hc hf) (by norm_num : (0 : ℝ) ≤ 4))
  apply (priceRate_bounds hc (S.orderScale_pos 1 n).le (price_mean_le S n)).1.trans
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  apply min_le_min (le_mul_of_one_le_left (baseline_pos hc).le (by norm_num))
  linarith only [mul_le_mul (far_mass hc hf).1 (price_mean_le S n)
    (S.orderScale_pos _ _).le (by positivity)]

theorem price_ceiling (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2) :
    ∃ K > (0 : ℝ), ∀ n c, 0 < c →
      risk S n c ≤ K * (baseline c * priceRate c (S.orderScale 1 n) (S.orderScale 2 n)) := by
  obtain ⟨A, hA, hu⟩ := h₁
  obtain ⟨B, hB, hv⟩ := h₂
  let K := max 1 (max (2 * A) B)
  have hk : 1 ≤ K := le_max_left _ _
  have hn := zero_lt_one.trans_le hk
  refine ⟨K * 2, by positivity, fun n c hc => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (priceRate_bounds hc (S.orderScale_pos 1 n).le (price_mean_le S n)).2 hn.le)
  rw [mul_min_of_nonneg _ _ hn.le]
  refine le_min ((risk_le_baseline S n hc).trans (le_mul_of_one_le_left (baseline_pos hc).le hk))
    (((risk_le_gap S n c).trans (gap_uncertainty S n hc).1).trans ?_)
  have ha : 2 * S.modulus n (moment 1) ≤ K * S.orderScale 1 n := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 2 * A ≤ K from
      (le_max_left _ _).trans (le_max_right _ _)) (S.orderScale_pos _ _).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu n) (by norm_num)
  have hb : S.modulus n (moment 2) ≤ K * S.orderScale 2 n :=
    (hv n).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (S.orderScale_pos _ _).le)
  rw [uncertainty, mul_add K, mul_comm 2, mul_assoc, mul_left_comm K, mul_left_comm K]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

theorem uniform_price_bounds (hi : BoundedInfo S)
    (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2) :
    ∃ K > (0 : ℝ), ∀ n c, 0 < c →
      relative S n c ≤ K * priceRate c (S.orderScale 1 n) (S.orderScale 2 n) ∧
      priceRate c (S.orderScale 1 n) (S.orderScale 2 n) ≤ K * relative S n c := by
  obtain ⟨A, hA, hl⟩ := price_floor hi
  obtain ⟨B, hB, hu⟩ := price_ceiling h₁ h₂
  refine ⟨max A B, by positivity, fun n c hc => ?_⟩
  have hp := baseline_pos hc
  have hn := priceRate_nonneg c (S.orderScale_pos 1 n).le (S.orderScale_pos 2 n).le
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
    rw [relative, div_le_iff₀ hp, mul_assoc, mul_comm _ (baseline c)]
    exact hu n c hc
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (relative_mem S n hc).1)
  rw [relative, ← mul_div_assoc, le_div_iff₀ hp, mul_comm _ (baseline c)]
  exact hl n c hc

theorem relative_price_rate (hi : BoundedInfo S)
    (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2) (hc : ∀ᶠ n in atTop, 0 < C n) :
    (fun n => relative S n (C n)) =Θ[atTop]
      fun n => priceRate (C n) (S.orderScale 1 n) (S.orderScale 2 n) := by
  obtain ⟨K, _, hl⟩ := uniform_price_bounds hi h₁ h₂
  exact theta_bounds (a := K) (b := K) (hc.mono fun n hn => (relative_mem S n hn).1)
    (.of_forall fun n => priceRate_nonneg _ (S.orderScale_pos 1 n).le (S.orderScale_pos 2 n).le)
    (hc.mono fun n hn => hl n _ hn)

theorem absolute_of_relative (hc : ∀ᶠ n in atTop, 0 < C n)
    (h : (fun n => relative S n (C n)) =Θ[atTop] A) :
    (fun n => risk S n (C n)) =Θ[atTop] fun n => baseline (C n) * A n := by
  have hh := (isTheta_refl (fun n => baseline (C n)) atTop).mul h
  refine IsTheta.trans (EventuallyEq.isTheta ?_) hh
  filter_upwards [hc] with n hn
  exact (mul_div_cancel₀ _ (baseline_pos hn).ne').symm

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
