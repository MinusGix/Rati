/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EntropyRemainder
import RatiSLT.MixtureEntropy

/-! # A cubic bound along an affine segment

The linear term integrates to zero. The error is controlled
by the excess third likelihood moment, which stays small
even if the two endpoint laws become indistinguishable.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning Rati.Math

variable {A : Type*} [Fintype A] {p q r z : ProbDist A ℝ} {t u s : ℝ}

theorem cubic_ratio {a : ℝ} (ha : 0 ≤ a) : |a - 1| ^ 3 ≤ a ^ 3 - 3 * a + 2 := by
  have he : |a - 1| ≤ a + 2 := by rw [abs_le]; constructor <;> linarith
  rw [pow_succ, sq_abs]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)

theorem cell_cubic {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    |cell x y t * log (cell x y t / x) - t * (y - x) - t ^ 2 / 2 * ((x - y) ^ 2 / x)| ≤
      2 * t ^ 3 * (x * (y / x) ^ 3 - 3 * y + 2 * x) := by
  have ha := div_nonneg hy hx.le
  have hh : -(1 / 2) ≤ t * (y / x - 1) := by linarith only [mul_nonneg ht.1 ha, ht.2]
  have he : cell x y t / x = 1 + t * (y / x - 1) := by unfold cell; field_simp; ring
  rw [he]
  have hs := entropy_remainder hh
  rw [abs_mul, abs_of_nonneg ht.1, mul_pow] at hs
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hs hx.le).trans ?_)
  · rw [← abs_of_nonneg hx.le, ← abs_mul, abs_of_pos hx]
    congr 1
    unfold cell
    field_simp
    ring
  have hc := mul_le_mul_of_nonneg_left (cubic_ratio ha)
    (mul_nonneg hx.le (mul_nonneg zero_le_two (pow_nonneg ht.1 3)))
  refine (le_of_eq (by ring)).trans (hc.trans_eq ?_)
  field_simp

/-- Moment of the likelihood ratio for q, taken under the reference p. -/
def ratioMoment (p q : ProbDist A ℝ) (k : ℕ) := p.expect (fun a => (q a / p a) ^ k)

theorem mixture_cubic (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (hr : ∀ a, r a = cell (p a) (q a) t) :
    |klDiv r p - t ^ 2 / 2 * p.referenceDistance p q| ≤
      2 * t ^ 3 * (ratioMoment p q 3 - 1) := by
  have hh (a : A) :
      |r a * log (r a / p a) - t * (q a - p a) -
        t ^ 2 / 2 * ((p a - q a) ^ 2 / p a)| ≤
        2 * t ^ 3 * (p a * (q a / p a) ^ 3 - 3 * q a + 2 * p a) := by
    rw [hr]
    exact cell_cubic (hp a) (q.nonneg a) ht
  have hu := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun a _ => hh a)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    p.sum_eq_one, q.sum_eq_one, sub_self, mul_zero, sub_zero, mul_one] at hu
  rw [show ∀ z : ℝ, z - 3 + 2 = z - 1 by intro z; ring] at hu
  exact hu

end Rati.SLT.Switch
