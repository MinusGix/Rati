/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RadixReserve
import Rati.Condensation.ShortBudget
import Rati.Condensation.ShortSeeds

/-!
# Sharing the logarithmic budget across all components and labels

Expanding each site into a fixed number of indicators multiplies
the inspection size by precisely that number.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open Real Set
variable {J D : Type} [Fintype D] {n k r N t : ℕ} {C : ℝ} {ρ : J → Law D}

theorem Budget.of_log (u : 1 < N) (c : 1 ≤ C) (w : ∀ j a, 1 ≤ C * (ρ j).p a)
    (a : 1 ≤ r) (l : r ≤ k) (p : n ≤ k)
    (b : 2 * C * inspectionSize k r ≤ t * log 2) : Budget ρ n k r N t := by
  obtain ⟨d,z,h,g⟩ := BitMoments.log_binomial c a l b
  have f : (2:ℝ)^t ≤ (N:ℝ)^t :=
    pow_le_pow_left₀ zero_le_two (by exact_mod_cast u) _
  have m := h.1
  have v := zero_lt_one.trans_le c
  refine ⟨u,a.trans d,d,le_trans ?_ f,C,v.le,w,le_trans ?_ f⟩
  · have o := SignedFilter.small_bound h r k
    rw [Fintype.card_coe]
    refine le_of_mul_le_mul_right (o.trans (le_trans ?_ g)) (pow_pos m r)
    exact pow_le_pow_left₀ (by positivity) (by nlinarith only [c,m]) _
  refine le_of_mul_le_mul_right ((count_bound (by positivity : 0 ≤ 2*C) h).trans
    (le_trans ?_ g)) (pow_pos m r)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) p

theorem budget_size [Finite J] [Nonempty D] (ρ : J → Law D) (u : 1 < N) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
      ∃ t : ℕ, (t : ℝ) ≤ A * inspectionSize n r ∧
        Budget ρ n (n * Fintype.card D) (r * Fintype.card D) N t := by
  obtain ⟨C,c,w⟩ := inverse_ceiling ρ
  have p : 0 < Fintype.card D := Fintype.card_pos
  have v := zero_lt_one.trans_le c
  have g : 0 < log 2 := log_pos one_lt_two
  refine ⟨(2*C/log 2 + 1) * Fintype.card D,by positivity,fun {n r} a l => ?_⟩
  have m := a.trans (Nat.le_mul_of_pos_right r p)
  have e := Nat.mul_le_mul_right (Fintype.card D) l
  obtain ⟨t,z,b⟩ := BitMoments.binomial_size c m e
  rw [inspectionSize_mul n r p,← mul_assoc] at z
  exact ⟨t,z,Budget.of_log u c w m e (Nat.le_mul_of_pos_right _ p) b⟩

end Rati.Condensation.Law.Marginal.Table
