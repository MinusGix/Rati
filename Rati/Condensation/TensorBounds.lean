/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.TransferWeights
import Mathlib.Tactic.Positivity

/-!
# Counting assignments and controlling a product on a distinguished set
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {A R δ : ℝ} {t : ℕ}

theorem sum_bound (l : 0 ≤ R) {f : I → ℂ} (h : ∀ i, ‖f i‖ ≤ R)
    (c : (Fintype.card I : ℝ) ≤ A) : ‖∑ i, f i‖ ≤ A * R := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => h i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right c l

theorem assignments_bound (c : (Fintype.card I : ℝ) ≤ A) :
    (Fintype.card (V → I) : ℝ) ≤ A ^ Fintype.card V := by
  rw [Fintype.card_fun,Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) c _

theorem count_slots (c : (Fintype.card I : ℝ) ≤ A) :
    (Fintype.card (Slot t → I) : ℝ) ≤ A ^ (8*t) := by
  simpa only [Fintype.card_fin] using assignments_bound (V := Slot t) c

omit [DecidableEq V] in
theorem prod_small (a : 0 ≤ A) (p : 0 ≤ δ) (q : δ ≤ 1)
    {f : V → ℂ} (b : ∀ v, ‖f v‖ ≤ A)
    {S : Finset V} (w : t ≤ S.card) (c : ∀ v ∈ S, ‖f v‖ ≤ A * δ) :
    ‖∏ v, f v‖ ≤ A ^ Fintype.card V * δ ^ t := by
  classical
  rw [norm_prod]
  calc
    _ ≤ ∏ v, A * (if v ∈ S then δ else 1) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => ?_)
      by_cases e : v ∈ S
      · rw [ite_eq_left e]; exact c _ e
      · rw [ite_eq_right e,mul_one]; exact b _
    _ = A ^ Fintype.card V * δ ^ S.card := by
      rw [prod_mul_distrib,prod_const,card_univ,← prod_filter,filter_mem_eq_inter,univ_inter,
        prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p q w) (pow_nonneg a _)

theorem pow_bound {m : ℕ} (a : 1 ≤ A) (l : m ≤ t) (f : Fin m → ℂ) (b : ∀ i, ‖f i‖ ≤ A) :
    ‖∏ i, f i‖ ≤ A ^ t := by
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => b i)).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ a l

end Rati.Condensation.Law.Marginal.Consensus
