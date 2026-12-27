/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.VolumeBound

/-!
# Size of a weighted ball of small subsets
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset
namespace WordKernel
variable {n k t : ℕ} {D : Type} [Fintype D] {b : ℝ}

/-- Compare the first t binomial coefficients at sizes n and t. -/
theorem choose_ratio (a : 0 < t) (l : t ≤ n) (h : k ≤ t) :
    (t.choose k : ℝ) * ((n:ℝ)/t)^k ≤ n.choose k := by
  have p : 0 < (t : ℝ) := Nat.cast_pos.mpr a
  have u : (t : ℝ) ≤ n := Nat.cast_le.mpr l
  have step (v i : ℕ) : ((v.choose (i+1) : ℕ) : ℝ) * (↑(i+1 : ℕ) : ℝ) =
      v.choose i * (↑(v-i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq v i
  induction k with
  | zero => simp
  | succ k ih =>
    have e : k ≤ t := by omega
    have s : (↑(t-k : ℕ) : ℝ) * (n/t) ≤ ↑(n-k : ℕ) := by
      rw [Nat.cast_sub e, Nat.cast_sub (e.trans l),← mul_div_assoc,div_le_iff₀ p]
      linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) k)]
    apply le_of_mul_le_mul_right _ (show 0 < (↑(k+1 : ℕ) : ℝ) by positivity)
    rw [mul_right_comm,step,step,pow_succ,mul_mul_mul_comm]
    exact mul_le_mul (ih e) s (by positivity) (by positivity)

theorem layers {M : Type} [AddCommMonoid M] (n t : ℕ) (f : ℕ → M) :
    ∑ s ∈ SignedFilter.small n t, f s.card =
      ∑ k ∈ Finset.range (t+1), n.choose k • f k := by
  let S := SignedFilter.small n t
  have e (s : Finset (Fin n)) (h : s ∈ S) : s.card ∈ Finset.range (t+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [← sum_fiberwise_of_maps_to e]
  refine sum_congr rfl fun k m => ?_
  have b : S.filter (fun s => s.card = k) = powersetCard k (univ : Finset (Fin n)) := by
    have l : k ≤ t := Nat.le_of_lt_succ (mem_range.mp m)
    ext s
    simp only [S,SignedFilter.small,mem_filter,mem_powersetCard,Finset.mem_univ,
      true_and,Finset.subset_univ]
    exact ⟨And.right, fun v => ⟨v.trans_le l,v⟩⟩
  rw [b]
  refine (sum_congr rfl (g := fun _ => f k) fun s h => congrArg f
    (mem_powersetCard.mp h).2).trans ?_
  rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin]

theorem volume_growth (κ : Law D) (x : Fin n → D) (a : 0 < t) (l : t ≤ n)
    (p : 0 ≤ b) (e : ∀ i, b ≤ weight κ (x i)) :
    (1 + b * (n / (t:ℝ))) ^ t ≤ volume κ x t := by
  have v : ∑ s ∈ SignedFilter.small n t, b ^ s.card ≤ volume κ x t := by
    refine sum_le_sum fun s _ => ?_
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => p) (fun i _ => e i)
  refine le_trans ?_ v
  rw [layers n t (fun k => b^k), add_comm,add_pow]
  refine sum_le_sum fun k h => ?_
  rw [one_pow,mul_one,mul_pow,nsmul_eq_mul,mul_assoc,mul_comm,mul_comm (((n:ℝ) / t)^k)]
  exact mul_le_mul_of_nonneg_right (choose_ratio a l
    (Nat.le_of_lt_succ (mem_range.mp h))) (by positivity)

end WordKernel

end Rati.Condensation.Law.Marginal
