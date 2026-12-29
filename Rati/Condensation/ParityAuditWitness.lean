/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAuditPower

/-!
# A four-symbol family attaining the decision bound

Column 0 is absent under 01, column 1 is absent under 10, and
column 3 is absent under 00. Only column 3 earns a positive gain
in the test. Column 2 holds the remaining mass.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public.Audit.Witness
open Set TwoReader Masks Rati.Learning
open Channel Rati.Math

variable (n : Noise)

def limit := (1 - ratio n) / (6 - 5 * ratio n)

theorem limit_pos : 0 < limit n := by
  have h := (ratio_mem n).2
  exact div_pos (sub_pos.mpr h) (by linarith)

variable (t : ℝ)

def row : State → Fin 4 → ℝ
  | (false, false) => ![ratio n * t, ratio n * t, 1 - 2 * ratio n * t, 0]
  | (false, true) => ![0, t, 1 - 3 * t, 2 * t]
  | (true, false) => ![t, 0, 1 - 3 * t, 2 * t]
  | (true, true) => ![(2 - ratio n) * t, (2 - ratio n) * t, 1 - (6 - 2 * ratio n) * t, 2 * t]

theorem row_sum (x : State) : ∑ i, row n t x i = 1 := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp [row, Fin.sum_univ_four] <;> ring

variable {t} (a : t ∈ Icc 0 (limit n))

include a in
theorem range : 0 ≤ 1 - 3 * t ∧ ratio n * (1 - 3 * t) ≤ 1 - (6 - 2 * ratio n) * t := by
  have p := (ratio_mem n).2
  have e := (le_div_iff₀ (by linarith : 0 < 6 - 5 * ratio n)).mp a.2
  refine ⟨?_, by linarith only [e]⟩
  have h := mul_nonneg (by linarith : 0 ≤ 6 - 5 * ratio n - 3 * (1 - ratio n)) a.1
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr p)
  linarith only [h, e]

include a in
theorem row_nonneg (x : State) (i : Fin 4) : 0 ≤ row n t x i := by
  have l := ratio_mem n
  have m := mul_nonneg l.1.le a.1
  have k := mul_le_of_le_one_left a.1 l.2.le
  have q := range n a
  have v := (mul_nonneg l.1.le q.1).trans q.2
  rcases x with ⟨_ | _, _ | _⟩ <;> fin_cases i <;> simp [row] <;>
    linarith only [a.1, q.1, k, m, v]

def experiment : Channel State (Fin 4) ℝ :=
  ⟨fun x => ⟨row n t x, row_nonneg n a x, row_sum n t x⟩⟩

theorem fits_columns (i : Fin 4) :
    Fits n (column (experiment n a) i) (if i = 3 then t else 0) := by
  have l := ratio_mem n
  have m := mul_nonneg l.1.le a.1
  have k := mul_le_of_le_one_left a.1 l.2.le
  have q := range n a
  have v := mul_le_of_le_one_left q.1 l.2.le
  fin_cases i <;> constructor
    <;> (try intro b; cases b)
    <;> norm_num [column, experiment, row, center]
    <;> linarith only [a.1, q.1, q.2, k, m, v]

theorem score :
    (experiment n a).bayesValue (prior n) (test n) - base n ≤ t * (n.p / 2) := by
  rw [← div_le_iff₀ (half_pos n.pos), ← total]
  refine (Finset.sum_le_sum fun i _ => (radius_le _ _ _).mpr (fits_columns n a i)).trans ?_
  simp

end Rati.Condensation.NoisyParity.Words.Public.Audit.Witness
