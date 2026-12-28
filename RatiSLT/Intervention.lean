/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DiagonalRisk

/-!
# Intervening on a demonstrator with a shared unknown bias

At demonstration i the normalized mismatch is bᵢ + aᵢ y, with known
adjustment bᵢ, known loading aᵢ and shared unknown y. The predictor is
x times this mismatch. Fitting a common slope of b on a separates the
reward x from the nuisance xy. A quadratic penalty handles zero columns
and unbounded fitted slopes without imposing a rank condition.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open BinaryRegression Rati.Learning Finset

/-- A design valid for every amplitude y in the unit interval about zero. -/
structure Intervention (ι : Type*) where
  loading : ι → ℝ
  adjustment : ι → ℝ
  valid : ∀ i, |adjustment i| + |loading i| ≤ 1

namespace Intervention

variable {ι : Type*} (D : Intervention ι)

def mismatch (y : ℝ) (i : ι) := D.adjustment i + D.loading i * y

theorem mismatch_bound {y : ℝ} (hy : |y| ≤ 1) (i : ι) :
    |D.mismatch y i| ≤ 1 := by
  refine (abs_add_le _ _).trans (le_trans ?_ (D.valid i))
  rw [abs_mul]
  exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hy) _

/-- Vector of half log odds. -/
def logits (x y : ℝ) (i : ι) := D.mismatch y i * x

theorem logits_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (i : ι) :
    |D.logits x y i| ≤ 1 := by
  rw [logits, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (D.mismatch_bound hy i)

variable [Fintype ι]

def cross := ∑ i, D.adjustment i * D.loading i

def biasScale := 2 + strength D.loading

theorem biasScale_ge : 2 ≤ D.biasScale :=
  le_add_of_nonneg_right (strength_nonneg _)

theorem biasScale_pos : 0 < D.biasScale := lt_of_lt_of_le (by norm_num) D.biasScale_ge

/-- Ridge regression slope of the known adjustments on the bias loadings. -/
def slope := D.cross / D.biasScale

def residual (i : ι) := D.adjustment i - D.slope * D.loading i

/-- Effective strength for estimating reward uniformly over the bias. -/
def rewardScale := 2 + strength D.residual + 2 * D.slope ^ 2

theorem rewardScale_ge : 2 ≤ D.rewardScale :=
  le_trans (le_add_of_nonneg_right (strength_nonneg _)) (le_add_of_nonneg_right (by positivity))

theorem rewardScale_pos : 0 < D.rewardScale := lt_of_lt_of_le (by norm_num) D.rewardScale_ge

theorem normal_equation : D.slope * D.biasScale = D.cross :=
  div_mul_cancel₀ _ D.biasScale_pos.ne'

theorem residual_cross : ∑ i, D.residual i * D.loading i = 2 * D.slope := by
  simp only [residual, sub_mul, mul_assoc, sum_sub_distrib, ← Finset.mul_sum, ← sq]
  have h := D.normal_equation
  unfold biasScale strength cross at h
  linarith

/-- Regression coordinates are x and xy + slope * x. -/
def columns : Fin 2 → ι → ℝ := ![D.residual, D.loading]

def coeff (x y : ℝ) : Fin 2 → ℝ := ![x, x * (y + D.slope)]

theorem predict_coeff (x y : ℝ) :
    predict D.columns (D.coeff x y) = D.logits x y := by
  ext i
  simp [predict, columns, coeff, logits, mismatch, residual, Fin.sum_univ_two]
  ring

theorem energy (z : Fin 2 → ℝ) :
    strength (predict D.columns z) =
      strength D.residual * z 0 ^ 2 + strength D.loading * z 1 ^ 2 +
        4 * D.slope * z 0 * z 1 := by
  have he (i : ι) : predict D.columns z i ^ 2 =
      D.residual i ^ 2 * z 0 ^ 2 + D.loading i ^ 2 * z 1 ^ 2 +
        D.residual i * D.loading i * (2 * z 0 * z 1) := by
    simp [predict, columns, Fin.sum_univ_two]
    ring
  simp only [strength, he, sum_add_distrib, ← Finset.sum_mul, D.residual_cross]
  ring

/-- Completing the square exactly diagonalizes prediction error plus
twice squared error in the original (x, xy) coordinates. -/
theorem complete_square (z : Fin 2 → ℝ) :
    D.rewardScale * z 0 ^ 2 + D.biasScale * z 1 ^ 2 =
      strength (predict D.columns z) + 2 * (z 0 ^ 2 + (z 1 - D.slope * z 0) ^ 2) := by
  rw [D.energy, rewardScale, biasScale]
  ring

theorem variational (m : ℝ) :
    2 + strength (fun i => D.adjustment i - m * D.loading i) + 2 * m ^ 2 =
      D.rewardScale + D.biasScale * (m - D.slope) ^ 2 := by
  have h := D.complete_square (D.coeff 1 (-m))
  rw [predict_coeff, show D.logits 1 (-m) = (fun i => D.adjustment i - m * D.loading i) by
    ext i; simp [logits, mismatch]; ring] at h
  simp only [coeff, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h
  linarith only [h]

theorem rewardScale_min :
    IsLeast (Set.range (fun m => 2 +
      strength (fun i => D.adjustment i - m * D.loading i) + 2 * m ^ 2)) D.rewardScale := by
  refine ⟨⟨D.slope, rfl⟩, ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  rw [D.variational]
  exact le_add_of_nonneg_right (mul_nonneg D.biasScale_pos.le (sq_nonneg _))

theorem rewardScale_eq :
    D.rewardScale = 2 + strength D.adjustment - D.cross ^ 2 / D.biasScale := by
  have h := D.variational 0
  simp only [zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    zero_sub, neg_sq] at h
  rw [h, slope]
  have := D.biasScale_pos
  field_simp
  ring

/-- The ridge term bounds the score even for collinear schedules. -/
def diagonal : DiagonalBound D.columns where
  weight := ![D.rewardScale, D.biasScale]
  pos j := by
    fin_cases j
    · exact D.rewardScale_pos
    · exact D.biasScale_pos
  dominates z := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [D.complete_square]
    exact le_add_of_nonneg_right (by positivity)

theorem gap_eq (z : Fin 2 → ℝ) :
    D.diagonal.gap z = 2 * (z 0 ^ 2 + (z 1 - D.slope * z 0) ^ 2) := by
  simp only [DiagonalBound.gap, DiagonalBound.distanceSq, diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, D.complete_square, add_sub_cancel_left]

theorem gap_coeff (x y u v : ℝ) :
    D.diagonal.gap (D.coeff x y - D.coeff u v) =
      2 * ((x - u) ^ 2 + (x * y - u * v) ^ 2) := by
  rw [D.gap_eq]
  simp [coeff]
  ring

/-- At zero reward the quadratic form factors into a square in x and a
shifted quadratic in the unknown amplitude. -/
theorem distanceSq_coeff (x y : ℝ) :
    D.diagonal.distanceSq (D.coeff x y) =
      (D.rewardScale + D.biasScale * (y + D.slope) ^ 2) * x ^ 2 := by
  simp [DiagonalBound.distanceSq, diagonal, coeff, Fin.sum_univ_two]
  ring

end Intervention
end Rati.SLT.DiscountProbe
