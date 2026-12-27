/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductEstimates
import Rati.Condensation.LetterInverse

/-!
# Precision and reserve bounds for any finite uniform alphabet
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open Consensus

variable {J D : Type} [Fintype D] {n k r t N b : ℕ}

structure Budget (ρ : J → Law D) (n k r N t : ℕ) : Prop where
  base : 1 < N
  pos : 0 < t
  order : r ≤ t
  count : (Fintype.card (BitMoments.Small k r) : ℝ) ≤ (N : ℝ) ^ t
  cost : ∃ C : ℝ, 0 ≤ C ∧ (∀ j a, 1 ≤ C * (ρ j).p a) ∧ degreeCost r n C ≤ (N : ℝ) ^ t

def reserve (N t : ℕ) : ℝ := 1 / (N:ℝ)^(2*t)
def tolerance (N t : ℕ) : ℝ := 1 / (N:ℝ)^(6*t)

theorem reserve_grid (a : 1 < N) (m : 6 * t ≤ b) : Radix N b (reserve N t) :=
  (Radix.unit (Nat.zero_lt_of_lt a) _).mono (by omega)

theorem fits (n : 1 < N) {x y : ℝ} (a : 0 ≤ x) (l : x ≤ (N : ℝ) ^ t) (d : y ≤ (N : ℝ) ^ t) :
    reserve N t * x * y ≤ 1 := by
  have g := Nat.zero_lt_of_lt n
  have w := mul_le_mul_of_nonneg_left l (show 0 ≤ reserve N t by unfold reserve; positivity)
  refine le_trans (mul_le_mul_of_nonneg_left d (by unfold reserve; positivity)) ?_
  refine (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (N : ℝ) ^ t)).trans_eq ?_
  rw [reserve,mul_assoc,← pow_add,← two_mul,one_div,inv_mul_cancel₀ (by positivity)]

theorem correction_fits (n : 1 < N) (h : 0 < t) :
    (N : ℝ) ^ t * (tolerance N t + ((N : ℝ) ^ t + 1) * tolerance N t) ≤ reserve N t := by
  have g : (2:ℝ) ≤ N := by exact_mod_cast n
  have a := one_le_two.trans g
  have w : (2:ℝ) ≤ (N : ℝ) ^ t := g.trans (le_self_pow₀ a h.ne')
  have p := Nat.zero_lt_of_lt n
  calc
    _ = (N : ℝ) ^ t * (((N : ℝ) ^ t + 2) * tolerance N t) := by ring
    _ ≤ (N : ℝ) ^ t * (((N : ℝ) ^ t + (N : ℝ) ^ t) * tolerance N t) := by
      have : 0 ≤ tolerance N t := by unfold tolerance; positivity
      gcongr
    _ ≤ (N : ℝ) ^ t * (((N:ℝ) * (N : ℝ) ^ t) * tolerance N t) := by
      have : 0 ≤ tolerance N t := by unfold tolerance; positivity
      rw [← two_mul]
      gcongr
    _ ≤ _ := by
      rw [reserve,tolerance,← pow_succ',← mul_assoc,← pow_add,← mul_div_assoc,mul_one,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ a (by omega)

open BitMoments in
theorem adjust_grid {u : Small k r → ℝ} (g : ∀ a, Radix N b (u a)) (s : Small k r) :
    Radix N b (adjust u s) := by
  refine Radix.sum fun a _ => (g a).mul (c := 0) ?_
  exact Radix.iff.mpr (by simpa only [pow_zero] using
    (show ∃ z : ℤ, 2 ^ 0 * coeff a.val s.val = (z:ℝ) from coeff_grid _ _))

theorem Budget.adjust_bound {ρ : J → Law D} (a : Budget ρ n k r N t)
    {u : BitMoments.Small k r → ℝ}
    (h : ∀ i, |u i| ≤ tolerance N t + ((N : ℝ) ^ t + 1) * tolerance N t)
    (s : BitMoments.Small k r) : 0 ≤ reserve N t + BitMoments.adjust u s := by
  suffices |BitMoments.adjust u s| ≤ reserve N t from by linarith only [(abs_le.mp this).1]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum
    (g := fun _ => tolerance N t + ((N:ℝ)^t + 1) * tolerance N t) (fun i _ => ?_)) ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (BitMoments.coeff_bound _ _)).trans (h i)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have l : 0 ≤ tolerance N t := by unfold tolerance; positivity
  exact (mul_le_mul_of_nonneg_right a.count (by positivity)).trans (correction_fits a.base a.pos)

end Rati.Condensation.Law.Marginal.Table
