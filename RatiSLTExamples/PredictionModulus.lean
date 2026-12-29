/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionCritical
import RatiSLT.SingleModulus
import RatiSLT.PooledMenu

/-! # Separating the sources of uncertainty in sign prediction

The modulus of the payoff gap controls, and is controlled by, the
moduli of the first two moments with their respective weights.
There can be no cancellation, even with multiple signs per person.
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

theorem continuous_gap (c : ℝ) : Continuous (gap c) :=
  (utility_continuous c true).sub (utility_continuous c false)

theorem affine_gap (c : ℝ) : (mixtures Signal).Affine (gap c) :=
  payoffGap_affine (u := utility c) (fun _ => polynomialAverage_affine _) true false

theorem gap_split (S : Schedule) (n : ℕ) (hc : 0 < c) :
    S.modulus n (gap c) ≤ r ↔ ∀ μ ν, S.contrast n μ ν ≤ 1 →
      2 * (1 + c) * |moment 1 μ - moment 1 ν| + |c - 1| * |moment 2 μ - moment 2 ν| ≤ r := by
  let f (μ : Population) := 2 * (1 + c) * moment 1 μ
  let h (μ : Population) := -(c - 1) * (1 + moment 2 μ)
  have he (μ) : gap c μ = f μ + h μ := by
    rw [gap_eq]
    unfold f h
    ring
  have ho (μ) : f (mirrorPopulation μ) = -f μ := by simp [f, mirror_moment]
  have hp (μ) : h (mirrorPopulation μ) = h μ := by norm_num [h, mirror_moment]
  rw [S.modulus_split_iff n (continuous_gap c) he ho hp]
  simp only [f, h, ← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * (1 + c))]

def uncertainty (S : Schedule) (n : ℕ) (c : ℝ) :=
  2 * (1 + c) * S.modulus n (moment 1) + |c - 1| * S.modulus n (moment 2)

theorem gap_uncertainty (S : Schedule) (n : ℕ) (hc : 0 < c) :
    S.modulus n (gap c) ≤ uncertainty S n c ∧
      uncertainty S n c ≤ 2 * S.modulus n (gap c) := by
  have h : 0 ≤ 2 * (1 + c) := by positivity
  constructor
  · refine (gap_split S n hc).mpr fun μ ν hμ => ?_
    exact add_le_add
      (mul_le_mul_of_nonneg_left (S.modulus_bound n (continuous_moment _) hμ) h)
      (mul_le_mul_of_nonneg_left (S.modulus_bound n (continuous_moment _) hμ) (abs_nonneg _))
  rw [uncertainty, two_mul (S.modulus n (gap c))]
  apply add_le_add
  · obtain ⟨μ, ν, hμ, he⟩ := S.modulus_attained n (continuous_moment 1)
    rw [he]
    exact le_trans ((mul_le_mul_of_nonneg_left (le_abs_self _) h).trans
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))))
      ((gap_split S n hc).mp le_rfl μ ν hμ)
  obtain ⟨μ, ν, hμ, he⟩ := S.modulus_attained n (continuous_moment 2)
  rw [he]
  exact le_trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
    (le_add_of_nonneg_left (mul_nonneg h (abs_nonneg _))))
    ((gap_split S n hc).mp le_rfl μ ν hμ)

theorem risk_le_gap (S : Schedule) (n : ℕ) (c : ℝ) :
    risk S n c ≤ S.modulus n (gap c) := by
  obtain ⟨z, hz⟩ := S.modulus_estimate n (continuous_gap c) (affine_gap c)
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  have he := (S.pooledFamily n).worstRisk_le_estimate (l := gap c) (z := z)
    (bounded_regret (utility_continuous c)) le_rfl
    (fun _ => ⟨le_rfl, (add_zero _).symm.le⟩) hz
  simpa only [risk, zero_div, zero_add] using he

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
