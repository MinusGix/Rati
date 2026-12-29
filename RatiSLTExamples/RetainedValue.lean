/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignValue

/-! # Quantifying the fraction of initial risk removed by data

Combine the gain from one sign with a second rule using the
estimated gap. This controls the value of the records when
the price ratio is comparable to the spread precision.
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

theorem cautious_relative (S : Schedule) (n : ℕ) (hc : 0 < c) :
    relative S n c ≤ 1 + 1 / c - 2 / (4 + 3 * S.modulus n (gap c)) := by
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  obtain ⟨z, hz⟩ := S.modulus_estimate n (continuous_gap c) (affine_gap c)
  let D := 4 + 3 * S.modulus n (gap c)
  have he := S.modulus_nonneg n (continuous_gap c)
  have hh : risk S n c ≤ 4 - 4 * (4 / D) / 2 :=
    (S.pooledFamily n).worstRisk_le_cautious (z := z)
      (bounded_regret (utility_continuous c)) (by norm_num : (0 : ℝ) < 4) he
      (fun μ => (gap_range hc μ).2) hz
  have hu : risk S n c ≤ 4 := by
    apply (risk_le_baseline S n hc).trans
    rw [baseline, div_le_iff₀ (by positivity)]
    linarith
  have ht : relative S n c = risk S n c / 4 + risk S n c / 4 / c := by
    unfold relative baseline
    field_simp
    ring
  rw [ht]
  have hl := div_le_div_of_nonneg_right (by linarith only [hu] : risk S n c / 4 ≤ 1) hc.le
  change _ ≤ 1 + 1 / c - 2 / D
  rw [show 4 / D = 2 * (2 / D) by ring] at hh
  linarith only [hh, hl]

theorem saved_fraction (hi : i < n) (hm : 0 < S.m i) (hN : 0 < S.N i)
    (hd : S.d i ≠ 0) (hc : 1 ≤ c) :
    (2 * gainFactor (S.d i) / (1 + gainFactor (S.d i))) /
      (4 + 3 * S.modulus n (gap c)) ≤ 1 - relative S n c := by
  have hg := gainFactor_pos hd
  have h := mul_le_mul_of_nonneg_left (cautious_relative S n (zero_lt_one.trans_le hc)) hg.le
  have hh := early_gain hi hm hN hc
  change relative S n c ≤ 1 - gainFactor (S.d i) / c at hh
  rw [div_right_comm, div_le_iff₀ (by positivity), mul_comm 2, mul_div_assoc]
  rw [div_eq_mul_one_div _ c] at hh
  linarith only [hh, h]

/-- A single constant works for every positive price and all
sufficiently late horizons, including at the consistency boundary. -/
theorem value_floor (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2)
    (hs : ∃ i, 0 < S.m i ∧ 0 < S.N i ∧ S.d i ≠ 0) :
    ∃ a > (0 : ℝ), ∀ᶠ n in atTop, ∀ c, 0 < c →
      a / (1 + priceRatio c * S.orderScale 2 n) ≤ 1 - relative S n c := by
  obtain ⟨i, hm, hN, hd⟩ := hs
  obtain ⟨K, hK, hu⟩ := gap_spread_bound h₁ h₂
  let g := gainFactor (S.d i)
  have hg : 0 < g := gainFactor_pos hd
  refine ⟨2 * g / (1 + g) / (4 + 3 * K), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop i] with n hi c hc
  have hp := one_le_priceRatio hc
  have hr := zero_lt_one.trans_le hp
  have hx := S.orderScale_pos 2 n
  rw [relative_ratio S n hc, ← div_mul_eq_div_div]
  apply le_trans _ (saved_fraction hi hm hN hd hp)
  have hn := S.modulus_nonneg n (continuous_gap (priceRatio c))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith only [hu n _ hp, mul_nonneg hr.le hx.le, hK]

theorem value_at_boundary (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2)
    (hs : ∃ i, 0 < S.m i ∧ 0 < S.N i ∧ S.d i ≠ 0) (hc : ∀ᶠ n in atTop, 0 < C n)
    {K : ℝ} (hK : 0 < K) (h : ∀ᶠ n in atTop, priceRatio (C n) * S.orderScale 2 n ≤ K) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, relative S n (C n) ≤ 1 - ε := by
  obtain ⟨a, ha, hu⟩ := value_floor h₁ h₂ hs
  refine ⟨a / (1 + K), by positivity, ?_⟩
  filter_upwards [hc, hu, h] with n hn hh ht
  have hp := zero_lt_one.trans_le (one_le_priceRatio hn)
  have hx := S.orderScale_pos 2 n
  exact le_sub_comm.mpr ((div_le_div_of_nonneg_left ha.le (by positivity)
    (add_le_add_right ht 1)).trans (hh _ hn))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
