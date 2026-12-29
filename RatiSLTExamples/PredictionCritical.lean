/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionRate

/-! # The critical cost scale under square-root decay

Retain one sign from each new person. At the boundary for
learning the mean, the transition between sampling noise and
hidden spread takes place at inverse square root log n.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
open Asymptotics
variable {t : ℕ → ℝ}
open Real

abbrev onePower (α : ℝ) := fun i : ℕ => decay α (i+1)

theorem power_budget (α : ℝ) (n : ℕ) :
    signBudget (fun _ => 1) (onePower α) n = strength (cumulative (decay α) n) := by
  simp [signBudget, strength, cumulative, onePower]

theorem power_sixth (ha : 1 / 6 < α) : Summable (fun i => (1 : ℝ) * onePower α i ^ 6) := by
  simp only [one_mul, onePower]
  rw [summable_nat_add_iff 1 (f := fun i => decay α i ^ 6)]
  have he (i : ℕ) : decay α i ^ 6 = ((i : ℝ) ^ (6 * α))⁻¹ := by
    rw [decay, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1
    push_cast
    ring
  simp_rw [he]
  exact Real.summable_nat_rpow_inv.mpr (by linarith)

theorem power_precision (ha : 1 / 6 < α) :
    MeanPrecision (successivePowers 1 α) (signScale (fun _ => 1) (onePower α)) :=
  meanPrecision_sixth (N := fun _ => 1) (d := onePower α) (by
    simpa only [Nat.cast_one] using power_sixth ha)

theorem scale_comparison {B x K : ℝ} (h : 0 ≤ B) (hx : 0 < x) (hk : 0 < K)
    (hl : x ≤ 2 + B) (hu : 2 + B ≤ K * x) :
    noiseScale B ≤ √2 * (√x)⁻¹ ∧ (√x)⁻¹ ≤ √K * noiseScale B := by
  have h₁ : 0 < √(1+B) := by positivity
  have h₂ : 0 < √x := by positivity
  unfold noiseScale
  constructor
  · rw [inv_le_iff_one_le_mul₀ h₁, mul_right_comm, ← div_eq_mul_inv, one_le_div h₂,
      ← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt (by linarith)
  rw [inv_le_iff_one_le_mul₀ h₂, mul_right_comm, ← div_eq_mul_inv, one_le_div h₁,
    ← sqrt_mul hk.le]
  exact sqrt_le_sqrt (by linarith)

def criticalScale (n : ℕ) := (√(Real.log n))⁻¹

theorem critical_comparison :
    ∀ᶠ n in atTop, signScale (fun _ => 1) (onePower (1 / 2)) n ≤ √2 * criticalScale n ∧
      criticalScale n ≤ √4 * signScale (fun _ => 1) (onePower (1 / 2)) n := by
  filter_upwards [critical_strength_bounds, eventually_gt_atTop 1] with n hn hn'
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
  have hp := signBudget_nonneg (fun _ => 1) (onePower (1 / 2)) n
  rw [power_budget] at hp
  unfold criticalScale signScale
  rw [power_budget]
  exact scale_comparison hp hlog (by norm_num) hn.1 hn.2

theorem critical_precision : MeanPrecision (successivePowers 1 (1 / 2)) criticalScale :=
  (power_precision (by norm_num : (1 / 6 : ℝ) < 1 / 2)).mono (by positivity : 0 < √2)
    (critical_comparison.mono fun _ h => h.1)

theorem critical_rate (hc : Tendsto C atTop (𝓝 1)) :
    (fun n => risk (successivePowers 1 (1 / 2)) n (C n)) =Θ[atTop]
      fun n => |C n - 1| + criticalScale n :=
  risk_rate (N := fun _ => 1) (d := onePower (1 / 2)) (cost_near hc) critical_precision
    (by positivity : 0 < √4)
    (critical_comparison.mono fun _ h => ⟨inv_nonneg.mpr (sqrt_nonneg _), h.2⟩)

theorem critical_slope (hc : Tendsto C atTop (𝓝[≠] 1))
    (ht : Tendsto (fun n => criticalScale n / |C n - 1|) atTop (𝓝 0)) :
    Tendsto (fun n => risk (successivePowers 1 (1 / 2)) n (C n) / |C n - 1|)
      atTop (𝓝 (1 / 4)) :=
  slope_from_mean (fun _ => rfl) critical_precision hc ht

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
