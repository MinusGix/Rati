/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorReflection
import RatiSLT.FiberAsymmetry

/-! # Balanced polynomial priors with opposite action preferences

At every odd order we can cancel the global imbalance exactly.
The remaining primitive is positive in the interior away from zero.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
variable {L : ℕ → ℝ → ℝ}
variable {m : ℕ} {v : ℝ → ℝ}

/-- Density relative to the uniform probability on the reward interval. -/
def balancedDensity (m : ℕ) (x : ℝ) :=
  1 + x ^ (2 * m + 1) * ((m + 1 : ℝ) - (m + 2 : ℝ) * x ^ 2) / (m + 3)

def balancedSlope (m : ℕ) (x : ℝ) :=
  ((m + 1 : ℝ) - (m + 2 : ℝ) * x ^ 2) / ((m + 1 : ℝ) * (m + 3))

theorem balanced_continuous (m : ℕ) : Continuous (balancedDensity m) := by
  unfold balancedDensity
  fun_prop

theorem balanced_at_zero (m : ℕ) : balancedDensity m 0 = 1 := by simp [balancedDensity]

theorem balanced_slope_zero (m : ℕ) : balancedSlope m 0 = 1 / (m + 3) := by
  simp only [balancedSlope, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero]
  field_simp

theorem balanced_positive (m : ℕ) (hx : x ∈ unitInterval) : 0 < balancedDensity m x := by
  have hh := abs_le.mpr hx
  have hu : x ^ 2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) hh (n := 2)
  have hb : |(m + 1 : ℝ) - (m + 2 : ℝ) * x ^ 2| ≤ m + 1 := by
    rw [abs_le]
    constructor
    · linarith only [Nat.cast_nonneg (α := ℝ) m, mul_le_of_le_one_right
        (by positivity : 0 ≤ (m + 2 : ℝ)) hu]
    exact sub_le_self _ (by positivity)
  have hl : |x ^ (2 * m + 1) * ((m + 1 : ℝ) - (m + 2 : ℝ) * x ^ 2) / (m + 3)| < 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (m + 3 : ℝ)), div_lt_one (by positivity),
      abs_mul, abs_pow]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hh)).trans hb).trans_lt
      (by linarith)
  unfold balancedDensity
  linarith only [(abs_lt.mp hl).1]

theorem balanced_flat (m : ℕ) : FlatEven (balancedDensity m) := by
  intro x
  simp only [balancedDensity, pow_succ, pow_mul, neg_mul, mul_neg, neg_div]
  ring

theorem balanced_odd (m : ℕ) : OddOrder (balancedDensity m) m (balancedSlope m) := by
  refine ⟨by unfold balancedSlope; fun_prop, fun x => ?_⟩
  simp only [balancedDensity, balancedSlope, pow_succ, pow_mul]
  field_simp
  ring

theorem balanced_primitive (m : ℕ) (x : ℝ) :
    fiberPrimitive (balancedDensity m) x =
      x ^ (2 * (m + 1)) * (1 - x ^ 2) / (m + 3) := by
  let d := fun u : ℝ => (2 * m + 2 : ℝ) * u ^ (2 * m + 1) -
    (2 * m + 4 : ℝ) * u ^ (2 * m + 3)
  have he : (fun u => balancedDensity m u - balancedDensity m (-u)) =
      fun u => d u / (m + 3) := by
    ext u
    rw [(balanced_odd m).difference, balancedSlope]
    unfold d
    field_simp
    ring
  have h₁ : Continuous (fun u : ℝ => (2 * m + 2 : ℝ) * u ^ (2 * m + 1)) := by fun_prop
  have h₂ : Continuous (fun u : ℝ => (2 * m + 4 : ℝ) * u ^ (2 * m + 3)) := by fun_prop
  rw [fiberPrimitive_eq (balanced_continuous m), he, intervalIntegral.integral_div]
  unfold d
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  field_simp
  ring

theorem balanced_imbalance (m : ℕ) : imbalance (balancedDensity m) = 0 := by
  rw [imbalance, ← fiberPrimitive_eq (balanced_continuous m), balanced_primitive]
  norm_num

end Rati.SLT.ProductModel
