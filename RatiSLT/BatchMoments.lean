/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SampleVariance
import RatiSLT.PopulationMean
import RatiSLT.FixedResponseTests
import RatiSLT.ScoreRemainder

/-! # Moments of a population in fresh batches

Each person supplies m conditionally independent actions with the
same known mismatch d. All their choices depend on the same signal x.
The panel contains independent draws from an arbitrary population
of signals on the unit interval centered at zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k : ℕ} {d : ℝ}

abbrev Signal := ↥ProductModel.unitInterval

abbrev Population := ProbabilityMeasure Signal

def power (k : ℕ) (x : Signal) := x.val ^ k

def moment (k : ℕ) := populationMean (power k)

def records (m : ℕ) (d : ℝ) : LawFamily Signal (Row m) where
  law x := (choice (d * x.val)).iid m
  measurable a := by
    simp only [ProbDist.iid_apply]
    exact Finset.measurable_fun_prod _ fun i _ =>
      (ProbePlan.measurable_choice _).comp (measurable_const.mul measurable_subtype_coe)

def info (m : ℕ) (d : ℝ) := m * d ^ 2

theorem info_strength (m : ℕ) (d : ℝ) : info m d = strength (fun _ : Fin m => d) := by
  simp [strength, info]

theorem power_integrable (k : ℕ) (μ : Population) : Integrable (power k) (μ : Measure Signal) :=
  (continuous_subtype_val.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem signal_bound (x : Signal) : |x.val| ≤ 1 := abs_le.mpr x.property

/-- The mean of the signed action divided by the known mismatch. -/
def response (d : ℝ) (x : Signal) := Real.tanh (d * x.val) / d

theorem response_bound (hd : 0 < d) (x : Signal) : |response d x| ≤ 1 := by
  rw [response, abs_div, abs_of_pos hd, div_le_one hd]
  exact (tanh_abs_le _).trans (by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le (signal_bound x))

theorem response_bias (hd : 0 < d) (x : Signal) : |response d x - x.val| ≤ d ^ 2 := by
  have hx : |d * x.val| ≤ d := by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le (signal_bound x)
  rw [response, div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd]
  exact (Local.tanh_cubic _).trans (mul_le_mul
    (sq_le_sq.mpr (hx.trans (le_abs_self _))) hx (abs_nonneg _) (sq_nonneg _))

theorem power_bias (hd : 0 < d) (x : Signal) (k : ℕ) :
    |response d x ^ k - power k x| ≤ k * d ^ 2 := by
  unfold power
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    have h := pow_le_one₀ (abs_nonneg _) (signal_bound x) (n := k)
    calc
      _ = |(response d x ^ k - x.val ^ k) * response d x +
          x.val ^ k * (response d x - x.val)| := by congr 1; ring
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_pow]
        exact add_le_add
          ((mul_le_of_le_one_right (abs_nonneg _) (response_bound hd x)).trans ih)
          ((mul_le_of_le_one_left (abs_nonneg _) h).trans (response_bias hd x))

def scaledSign (d : ℝ) (a : Bool) := d⁻¹ * sign a

theorem scaledSign_mean (d : ℝ) (x : Signal) :
    (choice (d * x.val)).expect (scaledSign d) = response d x := by
  unfold scaledSign
  rw [ProbDist.expect_const_mul, expect_sign, response, div_eq_inv_mul]

theorem scaledSign_second (d : ℝ) (x : Signal) :
    (choice (d * x.val)).expect (fun a => scaledSign d a ^ 2) = (d ^ 2)⁻¹ := by
  simp only [scaledSign, mul_pow, sign_sq, mul_one, ProbDist.expect_const, inv_pow]

theorem mean_sign_second (hm : 0 < m) (hd : 0 < d) (x : Signal) :
    ((records m d).law x).expect (fun a => ProbDist.sampleAverage (scaledSign d) a ^ 2) ≤
      1 + (info m d)⁻¹ := by
  refine ((choice (d * x.val)).second_sampleAverage (scaledSign d) hm).trans ?_
  rw [scaledSign_mean, scaledSign_second, info, mul_inv_rev, div_eq_mul_inv]
  exact add_le_add_left (by simpa using sq_le_sq.mpr (show
    |response d x| ≤ |(1 : ℝ)| by simpa using response_bound hd x)) _

/-- A product over k disjoint groups of floor(m/k) actions. Its
expected value is an exact power of the scaled response. -/
theorem block_table (hk : 0 < k) (hm : k ≤ m) (hd : 0 < d) :
    ∃ t : Row m → ℝ, ∀ x : Signal,
      ((records m d).law x).expect t = response d x ^ k ∧
      ((records m d).law x).expect (fun a => t a ^ 2) ≤
        (1 + (info (m / k) d)⁻¹) ^ k := by
  let f : Row (m / k) → ℝ := ProbDist.sampleAverage (scaledSign d)
  have hm' := Nat.div_pos hm hk
  obtain ⟨t, ht⟩ := ProbDist.extend_score (ProbDist.blockProduct f k) (Nat.div_mul_le_self m k)
  refine ⟨t, fun x => ?_⟩
  obtain ⟨h₁, h₂⟩ := ht (choice (d * x.val))
  rw [ProbDist.expect_blockProduct] at h₁
  rw [ProbDist.expect_blockProduct_sq] at h₂
  change ((choice (d * x.val)).iid m).expect t = _ ∧ _
  refine ⟨?_, h₂.trans_le ?_⟩
  · rw [h₁, show f = ProbDist.sampleAverage (scaledSign d) from rfl,
      ProbDist.expect_sampleAverage _ _ hm', scaledSign_mean]
  apply pow_le_pow_left₀ _ (mean_sign_second hm' hd x)
  exact Finset.sum_nonneg fun a _ => mul_nonneg (ProbDist.nonneg _ _) (sq_nonneg _)

end Rati.SLT.DiscountProbe.FreshPanel
