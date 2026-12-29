/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionImbalance

/-! # One sign and the value of learning at unbounded prices

The relative regret is of order normalized price imbalance
plus mean uncertainty at all horizons. For vanishing mismatch,
almost all of the no-data regret is removed exactly when prices
approach equality and the accumulated mean information diverges.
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
open Asymptotics
local instance : Nonempty Population := ⟨neutral⟩

theorem baseline_mem (hc : c ∈ Icc (1 / 2 : ℝ) 2) : baseline c ∈ Icc (1 : ℝ) 3 := by
  have hh : 0 < 1+c := by linarith only [hc.1]
  rw [baseline, mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh]
  constructor <;> linarith only [hc.1, hc.2]

theorem single_relative_bounds (hm : ∀ i, S.m i = 1) (n : ℕ) (hc : 0 < c) :
    (imbalance c + S.modulus n (moment 1)) / 54 ≤ relative S n c ∧
      relative S n c ≤ 6 * (imbalance c + S.modulus n (moment 1)) := by
  have h₁ := relative_floor hm n hc
  have h₂ := S.modulus_nonneg n (continuous_moment 1)
  have h₃ := relative_mem S n hc
  have h₄ := (imbalance_mem hc).1
  rcases le_total (imbalance c) (1/3) with he | he
  · have hn := balanced_of_small hc he
    have hb := baseline_mem hn
    have hr : relative S n c * baseline c = risk S n c := div_mul_cancel₀ _ (baseline_pos hc).ne'
    constructor
    · linarith only [mean_le_risk S n hn, h₁, hr, mul_le_mul_of_nonneg_left hb.2 h₃.1]
    have ht := (single_bounds hm n hn).2
    rw [← imbalance_mul hc] at ht
    linarith only [ht, hr, mul_le_mul_of_nonneg_left hb.1 h₃.1,
      mul_le_mul_of_nonneg_right hn.2 h₄, mul_le_mul_of_nonneg_right hn.2 h₂, h₄]
  have hl : S.modulus n (moment 1) ≤ 2 := by
    obtain ⟨μ, ν, _, hh⟩ := S.modulus_attained n (continuous_moment 1)
    linarith only [hh, (abs_le.mp (mean_signal_bound μ)).2, (abs_le.mp (mean_signal_bound ν)).1]
  constructor <;> linarith only [h₁, h₂, h₃.2, hl, he]

theorem single_relative_rate (hm : ∀ i, S.m i = 1) (hc : ∀ᶠ n in atTop, 0 < C n) :
    (fun n => relative S n (C n)) =Θ[atTop]
      fun n => imbalance (C n) + S.modulus n (moment 1) := by
  have h (n) (hn : 0 < C n) : 0 ≤ imbalance (C n) + S.modulus n (moment 1) :=
    add_nonneg (imbalance_mem hn).1 (S.modulus_nonneg n (continuous_moment 1))
  constructor
  · refine isBigO_iff.mpr ⟨6, ?_⟩
    filter_upwards [hc] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (h n hn), abs_of_nonneg (relative_mem S n hn).1]
    exact (single_relative_bounds hm n hn).2
  refine isBigO_iff.mpr ⟨54, ?_⟩
  filter_upwards [hc] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (h n hn), abs_of_nonneg (relative_mem S n hn).1]
  linarith only [(single_relative_bounds hm n hn).1]

theorem relative_zero_iff (hm : ∀ i, S.m i = 1) (hs : Vanishing S)
    (hc : ∀ᶠ n in atTop, 0 < C n) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 0) ↔
      Tendsto C atTop (𝓝 1) ∧ Pooled S 1 := by
  have he (h : Tendsto C atTop (𝓝 1)) :
      Tendsto (fun n => baseline (C n)) atTop (𝓝 2) := by
    have hh := (h.const_mul 4).div (h.const_add 1) (by norm_num)
    norm_num [Pi.div_def] at hh
    exact hh
  constructor
  · intro ht
    have h : Tendsto C atTop (𝓝 1) := by
      apply (imbalance_zero_iff hc).mp
      refine squeeze_zero' (hc.mono fun _ hn => (imbalance_mem hn).1) ?_
        (show Tendsto (fun n => 6 * relative S n (C n)) atTop (𝓝 0) by
          simpa only [mul_zero] using ht.const_mul 6)
      filter_upwards [hc] with n hn
      linarith only [relative_floor hm n hn]
    refine ⟨h, ((moving_threshold hs h one_pos).mp ?_).1⟩
    have hh := ht.mul (he h)
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hc] with n hn
    exact div_mul_cancel₀ _ (baseline_pos hn).ne'
  rintro ⟨h, hp⟩
  have hl := (moving_threshold hs h one_pos).mpr ⟨hp, .inl rfl⟩
  simpa only [relative, Pi.div_def, zero_div] using hl.div (he h) (by norm_num)

theorem relative_criterion (hs : Vanishing (oneSign N d)) (hc : ∀ᶠ n in atTop, 0 < C n) :
    Tendsto (fun n => relative (oneSign N d) n (C n)) atTop (𝓝 0) ↔
      Tendsto C atTop (𝓝 1) ∧ Tendsto (signBudget N d) atTop atTop := by
  rw [relative_zero_iff (fun _ => rfl) hs hc, pooled_one_sign]

theorem cheap_prediction (S : Schedule) (hc : ∀ᶠ n in atTop, 0 < C n)
    (ht : Tendsto C atTop (𝓝 0)) : Tendsto (fun n => risk S n (C n)) atTop (𝓝 0) := by
  have he := (ht.const_mul 4).div (ht.const_add 1) (by norm_num)
  have hu : Tendsto (fun n => baseline (C n)) atTop (𝓝 0) := by
    simpa [Pi.div_def, baseline] using he
  refine squeeze_zero' ?_ (hc.mono fun n hn => risk_le_baseline S n hn) hu
  filter_upwards [hc] with n hn
  exact le_trans (div_nonneg (S.crossing_nonneg n (continuous_gap (C n))) (by norm_num))
    (crossing_bounds S n (C n)).1

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
