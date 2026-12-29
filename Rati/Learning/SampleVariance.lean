/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SampleBlocks

/-! # Second moments and bias of an independent sample average -/

noncomputable section
namespace Rati.Learning.ProbDist

variable {A : Type*} [Fintype A] (p : ProbDist A ℝ) {n m : ℕ}

def sampleAverage (f : A → ℝ) (w : Fin n → A) :=
  (n : ℝ)⁻¹ * ∑ i, f (w i)

theorem expect_sampleAverage (f : A → ℝ) (hn : 0 < n) :
    (p.iid n).expect (sampleAverage f) = p.expect f := by
  unfold sampleAverage
  rw [expect_const_mul]
  have he : (p.iid n).expect (fun w => ∑ i, f (w i)) = ∑ _ : Fin n, p.expect f := by
    rw [expect_sum (p.iid n) (fun (i : Fin n) (w : Fin n → A) => f (w i))]
    exact Finset.sum_congr rfl fun i _ => expect_pi_eval (fun _ : Fin n => p) i f
  rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

theorem centered_second (f : A → ℝ) (a : ℝ) :
    p.expect (fun x => (f x - a) ^ 2) =
      p.expect (fun x => f x ^ 2) - (p.expect f) ^ 2 + (p.expect f - a) ^ 2 := by
  simp only [sub_sq, expect_add, expect_sub, expect_const, expect_mul_const, expect_const_mul]
  ring

theorem variance_sampleAverage (f : A → ℝ) (hn : 0 < n) :
    (p.iid n).expect (fun w => (sampleAverage f w - p.expect f) ^ 2) =
      (p.expect (fun x => f x ^ 2) - (p.expect f) ^ 2) / n := by
  have hz : (n : ℝ) ≠ 0 := by positivity
  have he (w : Fin n → A) :
      (sampleAverage f w - p.expect f) ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 * (∑ i, (f (w i) - p.expect f)) ^ 2 := by
    rw [sampleAverage, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_pow, mul_sub, inv_mul_cancel_left₀ hz]
  simp_rw [he]
  rw [expect_const_mul, iid, expect_pi_sum_sq _ (fun _ x => f x - p.expect f)
    (fun _ => by rw [expect_sub, expect_const, sub_self]), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, centered_second, sub_self]
  field_simp
  ring

theorem second_sampleAverage (f : A → ℝ) (hn : 0 < n) :
    (p.iid n).expect (fun w => sampleAverage f w ^ 2) ≤
      (p.expect f) ^ 2 + p.expect (fun x => f x ^ 2) / n := by
  have he := p.variance_sampleAverage f hn
  rw [centered_second, expect_sampleAverage _ _ hn, sub_self, sub_div] at he
  linarith [div_nonneg (sq_nonneg (p.expect f)) (Nat.cast_nonneg (α := ℝ) n)]

/-- The stochastic term in mean squared error plus the squared bias. -/
theorem sample_mse (f : A → ℝ) (hn : 0 < n) (a : ℝ) :
    (p.iid n).expect (fun w => (sampleAverage f w - a) ^ 2) ≤
      p.expect (fun x => f x ^ 2) / n + (p.expect f - a) ^ 2 := by
  rw [centered_second, expect_sampleAverage _ _ hn]
  linarith [p.second_sampleAverage f hn]

theorem chance_sq (f : A → ℝ) {ε : ℝ} (hε : 0 < ε) :
    p.chance (fun x => ε ≤ |f x|) * ε ^ 2 ≤ p.expect (fun x => f x ^ 2) := by
  rw [chance, ← expect_mul_const]
  apply p.expect_mono
  intro x
  split
  · rename_i h
    rw [one_mul]
    exact sq_le_sq.mpr ((abs_of_pos hε).trans_le h)
  simp [sq_nonneg]

end Rati.Learning.ProbDist
