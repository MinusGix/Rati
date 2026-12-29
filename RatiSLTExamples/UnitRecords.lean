/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.GroupingGain

/-! # One unit of exposure in every round

Round i has i+1 signs at mismatch 1/sqrt(i+1).
Either one individual supplies the entire record, or
every sign comes from a different individual.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}

def unitRecords : Schedule where
  m i := i + 1
  N _ := 1
  d i := (√((i : ℝ) + 1))⁻¹

theorem unitRecords_vanishing : Vanishing unitRecords := by
  refine ⟨.of_forall fun i => by change 0 < (√((i : ℝ) + 1))⁻¹; positivity, ?_⟩
  have hh := tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (tendsto_sqrt_atTop.comp hh).inv_tendsto_atTop

theorem unitRecords_info (i : ℕ) : info (unitRecords.m i) (unitRecords.d i) = 1 := by
  simp only [unitRecords, info, Nat.cast_add, Nat.cast_one, inv_pow, sq_sqrt (by positivity :
    (0 : ℝ) ≤ i + 1)]
  exact mul_inv_cancel₀ (by positivity)

theorem unitRecords_exposure (n : ℕ) : unitRecords.exposure n = n := by
  rw [Schedule.exposure]
  simp only [unitRecords_info, mul_one]
  simp [unitRecords]

theorem unitRecords_pooled : Pooled unitRecords 1 :=
  (pooled_one_iff_exposure _).mpr (tendsto_natCast_atTop_atTop.congr
    fun n => (unitRecords_exposure n).symm)

theorem unitRecords_matched :
    LongerRecords unitRecords.separate unitRecords ∧
      (∀ n, unitRecords.separate.exposure n = n) ∧
      (∀ i, unitRecords.separate.N i = i + 1 ∧ unitRecords.separate.m i = 1) := by
  rw [unitRecords.separate_exposure]
  exact ⟨Schedule.separate_longer (by intro i; exact Nat.succ_pos i),
    unitRecords_exposure, fun i => ⟨Nat.one_mul _, rfl⟩⟩

theorem unitRecords_efficiency : 3 ^ 2 < strongEfficiency 1 := by
  have he : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1 : ℝ)]
  have hh := pow_le_pow_left₀ zero_le_two he 4
  rw [← exp_nat_mul] at hh
  norm_num [strongEfficiency] at hh ⊢
  linarith

def unitPrice (n : ℕ) := 3 * windowScale n

theorem unitPrice_eq : unitPrice = exposurePrice unitRecords 3 := by
  funext n
  rw [exposurePrice, unitRecords_exposure, unitPrice]

theorem unitRecords_gain (hp : 0 < p.val) (hp' : p.val < 1) :
    groupingGain unitRecords p unitPrice =Θ[atTop] fun n => log n := by
  rw [unitPrice_eq]
  have hh := grouping_gain unitRecords_pooled unitRecords_vanishing.limit zero_lt_one
    (show Tendsto (fun i => info (unitRecords.m i) (unitRecords.d i)) atTop (𝓝 1) by
      simp only [unitRecords_info]; exact tendsto_const_nhds)
    hp hp' (by norm_num : (2 : ℝ) < 3) unitRecords_efficiency
  simpa only [unitRecords_exposure] using hh

theorem unitRecords_rates (hp : 0 < p.val) (hp' : p.val < 1) :
    let ρ := equalMeanPrior p uniformWeight 0
    (bestRisk unitRecords ρ unitPrice =Θ[atTop] fun n => 1 / (√n * √(log n))) ∧
    (bestRisk unitRecords.separate ρ unitPrice =Θ[atTop] fun n => √(log n) / √n) := by
  rw [unitPrice_eq]
  constructor
  · have hh := grouped_rate unitRecords_pooled unitRecords_vanishing.limit zero_lt_one
      (show Tendsto (fun i => info (unitRecords.m i) (unitRecords.d i)) atTop (𝓝 1) by
        simp only [unitRecords_info]; exact tendsto_const_nhds)
      hp hp' (by norm_num : (0 : ℝ) < 3) unitRecords_efficiency
    simpa only [unitRecords_exposure] using hh
  simpa only [unitRecords_exposure] using separated_rate unitRecords_pooled
    unitRecords_vanishing.limit hp hp' (by norm_num : (2 : ℝ) < 3)

theorem unitRecords_diverges (hp : 0 < p.val) (hp' : p.val < 1) :
    Tendsto (groupingGain unitRecords p unitPrice) atTop atTop := by
  have hh (n : ℕ) : 0 ≤ groupingGain unitRecords p unitPrice n :=
    div_nonneg ((unitRecords.separate.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _)
      ((unitRecords.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _)
  have he := (unitRecords_gain hp hp').tendsto_norm_atTop_iff
  simp only [Function.comp_def, Real.norm_of_nonneg (hh _)] at he
  exact he.mpr (tendsto_norm_atTop_atTop.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
