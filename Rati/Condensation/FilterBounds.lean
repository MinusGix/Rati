/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedFilter

/-!
# Bounds for the two tails

One side of the correction may grow exponentially. For the other
side all but r of the factors have absolute value at most one half.
A weighted binomial sum makes the total exponentially small.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset
namespace SignedFilter
variable {n r : ℕ} {c : ℝ}

theorem binomial (u v : ℝ) (n : ℕ) :
    (u + v) ^ n = ∑ s : Finset (Fin n), u ^ s.card * v ^ sᶜ.card := by
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    Fintype.prod_add (fun _ : Fin n => u) (fun _ => v)

theorem small_bound {z : ℝ} (u : z ∈ Ioc (0 : ℝ) 1) (r n : ℕ) :
    ((small n r).card : ℝ) * z ^ r ≤ (1 + z) ^ n := by
  rw [add_comm,binomial]
  have a := u.1
  simp only [one_pow,mul_one]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (small n r))
    fun _ _ _ => by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ h => pow_le_pow_of_le_one a.le u.2 (mem_filter.mp h).2

theorem card_bound (n r : ℕ) : ((small n r).card : ℝ) ≤ 2 ^ n := by
  simpa only [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
    Nat.cast_le (α := ℝ) |>.mpr (card_le_univ (small n r))

theorem factor_bound (a : |c| ≤ 1) (b : Bool) : |factor c b| ≤ 2 := by
  cases b <;> simp only [factor,Bool.false_eq_true,↓reduceIte]
  · norm_num
  exact (abs_add_le _ _).trans (by norm_num; linarith only [a])

theorem low_bound (a : |c| ≤ 1) (r : ℕ) (w : Fin n → Bool) :
    |low c r w| ≤ (2:ℝ) ^ (2 * n) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (2:ℝ)^n) ?_).trans ?_)
  · intro s _
    rw [term,Finset.abs_prod]
    have h (i : Fin n) : |if i ∈ s then -c else c| ≤ 1 := by split <;> simpa using a
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun _ _ => abs_nonneg _)
        (fun i _ => factor_bound (h i) (w i))
  rw [sum_const,nsmul_eq_mul,two_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (card_bound _ _) (by positivity)

theorem tail_bound (a : c ∈ Icc (0 : ℝ) 1) (r : ℕ) (w : Fin n → Bool) :
    |low (-c) r w| ≤ (8:ℝ) ^ r * (3 / 4) ^ n := by
  rw [show (3:ℝ)/4 = 1 / 4 + 1 / 2 by norm_num,binomial,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ (small n r)) fun _ _ _ => by positivity))
  refine sum_le_sum fun s hs => ?_
  have l : s.card ≤ r := (mem_filter.mp hs).2
  have e (b : Bool) : |factor (-c) b| ≤ 1 / 2 := by
    cases b <;> simp only [factor,Bool.false_eq_true,↓reduceIte] <;>
      apply abs_le.mpr <;> constructor <;> linarith only [a.1,a.2]
  have d := factor_bound (show |c| ≤ 1 by rw [abs_of_nonneg a.1]; exact a.2)
  rw [term_split,neg_neg,abs_mul,Finset.abs_prod,Finset.abs_prod]
  refine (mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => d (w i))
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => e (w i))
    (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
  rw [prod_const,prod_const,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ = (8:ℝ)^s.card * (1 / 4)^s.card := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) l) (by positivity)

end SignedFilter

end Rati.Condensation.Law.Marginal
