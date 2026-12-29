/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MovingPrediction
import RatiSLT.MovingLoss

/-! # The cost threshold and the scale of the transition

Converging costs give the same limiting regret as the limiting
cost. Rates can be very different. With one sign per person, the
absolute imbalance and the noise scale both force regret. If the
mean is estimable more precisely than the imbalance, the leading
constant is exactly one quarter in a single joint limit.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}

theorem gap_change (c b : ℝ) (μ : Population) :
    |gap c μ - gap b μ| ≤ 4 * |c - b| := by
  have h₂ : |moment 2 μ| ≤ 1 := by
    have h : ∀ᵐ x ∂(μ : Measure Signal), ‖power 2 x‖ ≤ (1 : ℝ) :=
      .of_forall fun x => by
        rw [power, Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (signal_bound x)
    simpa only [moment, populationMean, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const h
  rw [show gap c μ - gap b μ = (2 * moment 1 μ - (1 + moment 2 μ)) * (c - b)
    by rw [gap_eq, gap_eq]; ring, abs_mul]
  have hm := abs_le.mp (mean_signal_bound μ)
  exact mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨by linarith only [hm.1, (abs_le.mp h₂).2], by linarith only [hm.2, (abs_le.mp h₂).1]⟩)
      (abs_nonneg _)

theorem regret_change (c b : ℝ) (μ : Population) (a : Bool) :
    |actionRegret (utility c) μ a - actionRegret (utility b) μ a| ≤ 4 * |c - b| := by
  rw [actionRegret, actionRegret, Rati.Math.finMax_bool, Rati.Math.finMax_bool,
    ← max_sub_sub_right, ← max_sub_sub_right (utility b μ true) (utility b μ false)]
  cases a
  · rw [sub_self, sub_self]
    exact (abs_max_sub_max_le_abs _ _ _).trans (gap_change c b μ)
  rw [sub_self, sub_self, max_comm, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show utility c μ false - utility c μ true - (utility b μ false - utility b μ true) =
    -(gap c μ - gap b μ) by unfold gap; ring, abs_neg]
  exact gap_change c b μ

theorem moving_price (S : Schedule) (h : Tendsto C atTop (𝓝 c)) :
    Tendsto (fun n => risk S n (C n)) atTop (𝓝 (priceLimit S c)) := by
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  refine moving_worstRisk (P := S.pooledFamily)
    (fun n => bounded_regret (utility_continuous (C n)))
    (bounded_regret (utility_continuous c)) (fun n => regret_change (C n) c) ?_ (price_limit S c)
  simpa using ((h.sub_const c).abs.const_mul 4)

theorem moving_threshold (hs : Vanishing S) (h : Tendsto C atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun n => risk S n (C n)) atTop (𝓝 0) ↔
      Pooled S 1 ∧ (c = 1 ∨ Pooled S 2) := by
  have ht : priceLimit S c = 0 ↔ Pooled S 1 ∧ (c = 1 ∨ Pooled S 2) :=
    (pooled_worst_zero_iff hs (continuous_actionRegret (utility_continuous c))
      (actionRegret_nonneg _)).trans
      ((pooled_action_uniform_iff hs (continuous_actionRegret (utility_continuous c))
        (actionRegret_nonneg _)).symm.trans (threshold hs hc))
  exact ⟨fun hv => ht.mp (tendsto_nhds_unique (moving_price S h) hv),
    fun hh => (ht.mpr hh) ▸ moving_price S h⟩

theorem residual_lower (hc : c ∈ Icc (1 / 2 : ℝ) 2) :
    |c - 1| / 8 ≤ residual c := by
  have h : mass c ≤ 1 / 2 := by
    rw [mass, div_le_iff₀ (denom_pos (by linarith only [hc.1]))]
    rcases le_total 1 c with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hc.2]
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hc.1]
  unfold residual
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (c - 1))]

theorem one_sign_lower (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) (hc : c ∈ Icc (1 / 2 : ℝ) 2) :
    (|c - 1| + noiseScale (signBudget N d n)) / 16 ≤ risk (oneSign N d) n c := by
  have h₁ := (residual_lower hc).trans (cost_floor (S := oneSign N d) (fun _ => rfl) n
    (by linarith only [hc.1]))
  have h₂ := noise_floor (oneSign N d) n hc
  rw [actionBudget_one] at h₂
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1 / 4)))
    (noiseScale_pos (signBudget_nonneg N d n)).le
  linarith only [h₁, h₂, he, (noiseScale_pos (signBudget_nonneg N d n)).le]

theorem joint_slope (hm : ∀ i, S.m i = 1) {e : ℕ → ℝ}
    (he : ∀ᶠ n in atTop, ∃ z : S.Retained n → ℝ,
      ∀ μ, (S.pooled n μ).expect (fun w => |z w - moment 1 μ|) ≤ e n)
    (hc : Tendsto C atTop (𝓝[≠] 1))
    (ht : Tendsto (fun n => e n / |C n - 1|) atTop (𝓝 0)) :
    Tendsto (fun n => risk S n (C n) / |C n - 1|) atTop (𝓝 (1 / 4)) := by
  have h := hc.mono_right nhdsWithin_le_nhds
  have hp := h.eventually (lt_mem_nhds zero_lt_one)
  have hu := ((h.const_add 1).const_mul 2).mul ht
  rw [mul_zero] at hu
  have ha := hu.const_add (1 / 4)
  rw [add_zero] at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (residual_slope.comp hc) ha ?_ ?_
  · filter_upwards [hp] with n hn using
      div_le_div_of_nonneg_right (cost_floor hm n hn) (abs_nonneg _)
  filter_upwards [hp, he, hc.eventually self_mem_nhdsWithin] with n hn hz hne
  obtain ⟨z, hz⟩ := hz
  have hj : 0 < |C n - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  refine (div_le_div_of_nonneg_right (risk_le_mean hz hn) hj.le).trans_eq ?_
  field_simp

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
