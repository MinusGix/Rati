/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SinglePrecision

/-! # When the noise scale is attainable

For the simple weighted sum it suffices that the fourth-power
budget is at most of order the square root of the ordinary
budget. A finite sixth-power budget implies this by Cauchy–Schwarz.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments Real
open scoped ENNReal Topology

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ} {μ ν : Population} {a : Fin n → ℝ}

variable {S : Schedule} {t u : ℕ → ℝ}

/-- Uniform expected absolute error at most a constant times t. -/
def MeanPrecision (S : Schedule) (t : ℕ → ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∀ᶠ n in atTop, ∃ z : S.Retained n → ℝ,
    ∀ μ, (S.pooled n μ).expect (fun w => |z w - moment 1 μ|) ≤ K * t n

theorem MeanPrecision.mono (h : MeanPrecision S t) {C : ℝ} (hc : 0 < C)
    (hu : ∀ᶠ n in atTop, t n ≤ C * u n) : MeanPrecision S u := by
  obtain ⟨K, hk, he⟩ := h
  refine ⟨K * C, mul_pos hk hc, ?_⟩
  filter_upwards [he, hu] with n hn ht
  obtain ⟨z, hz⟩ := hn
  exact ⟨z, fun μ => (hz μ).trans ((mul_le_mul_of_nonneg_left ht hk.le).trans_eq
    (mul_assoc _ _ _).symm)⟩

abbrev signScale (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) := noiseScale (signBudget N d n)

theorem signScale_pos (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) : 0 < signScale N d n :=
  noiseScale_pos (signBudget_nonneg N d n)

theorem meanError_le {K : ℝ}
    (h : fourthBudget N d n ≤ K * √(1 + signBudget N d n)) :
    meanError N d n ≤ (2 + K) * signScale N d n := by
  let B := signBudget N d n
  have hp : 0 ≤ B := signBudget_nonneg _ _ _
  have hs : 1 ≤ √(1 + B) := one_le_sqrt.mpr (le_add_of_nonneg_right hp)
  have he : (1 + fourthBudget N d n) / (1 + B) ≤ (1 + K) * (√(1 + B))⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    conv => rhs; rhs; rw [← sq_sqrt (by positivity : 0 ≤ 1 + B)]
    have hh : 0 < √(1+B) := by positivity
    rw [mul_assoc, sq, inv_mul_cancel_left₀ hh.ne' _]
    linarith only [hs, h]
  unfold meanError signScale noiseScale
  linarith only [he]

theorem meanPrecision_fourth {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ n in atTop, fourthBudget N d n ≤ K * √(1 + signBudget N d n)) :
    MeanPrecision (oneSign N d) (signScale N d) := by
  refine ⟨2 + K, by positivity, ?_⟩
  filter_upwards [h] with n hn
  exact ⟨weightedSigns N d (directWeights N d n),
    fun μ => (direct_error N d n μ).trans (meanError_le hn)⟩

theorem fourthBudget_le (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) :
    fourthBudget N d n ≤
      √(signBudget N d n) * √(∑ i : Fin n, (N i : ℝ) * d i ^ 6) := by
  refine le_trans ?_ (sum_sqrt_mul_sqrt_le Finset.univ
    (fun i : Fin n => by positivity : ∀ i : Fin n, 0 ≤ (N i : ℝ) * d i ^ 2)
    (fun i : Fin n => by positivity : ∀ i : Fin n, 0 ≤ (N i : ℝ) * d i ^ 6))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sqrt_mul (by positivity), show (N i : ℝ) * d i ^ 2 * (N i * d i ^ 6) =
    ((N i : ℝ) * d i ^ 4) ^ 2 by ring, sqrt_sq (by positivity)]

theorem meanPrecision_sixth (h : Summable fun i => (N i : ℝ) * d i ^ 6) :
    MeanPrecision (oneSign N d) (signScale N d) := by
  refine meanPrecision_fourth (sqrt_nonneg (∑' i, (N i : ℝ) * d i ^ 6)) (.of_forall fun n => ?_)
  refine (fourthBudget_le N d n).trans ?_
  rw [mul_comm, Fin.sum_univ_eq_sum_range (fun i => (N i : ℝ) * d i ^ 6)]
  exact mul_le_mul (sqrt_le_sqrt (h.sum_le_tsum _ (fun i _ => by positivity)))
    (sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)) (sqrt_nonneg _) (sqrt_nonneg _)

end Rati.SLT.DiscountProbe.FreshPanel
