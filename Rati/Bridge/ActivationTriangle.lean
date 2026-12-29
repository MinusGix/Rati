/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ActivationAlternatives

/-!
# A gap for three competing resources

One block sees three signals. Each of three plans pays one unit of
setup and earns one unit on a distinct pair of signals. The best
disjoint assignment earns 1. Even the best allocation of the three
fees leaves a sum of best per-signal margins of 3/2.
-/

namespace Rati.Bridge.ActivationTriangle

open Finset Activation ActivationAlternatives

def seen (_ : Unit) : Finset (Fin 3) := univ

def cost (_ : Unit) : ℚ := 1

def gross (k s : Fin 3) : ℚ := if k = s then 0 else 1

private theorem total : ∀ k, ∑ s, gross k s = 2 := by decide +kernel

/-- One active plan earns at most 2 before setup. With two or more
plans at most 3 can be earned in total, and setup costs at least 2. -/
theorem primal_upper (T : Fin 3 → Finset (Fin 3))
    (hd : ∀ i j, i ≠ j → Disjoint (T i) (T j)) :
    ∑ k, net seen (gross k) cost (T k) ≤ 1 := by
  let live := univ.filter fun k => (T k).Nonempty
  have fees (k) : (∑ b ∈ active seen (T k), cost b) =
      if (T k).Nonempty then 1 else 0 := by
    rw [active, sum_filter]
    simp [seen, cost, Finset.Nonempty]
    split <;> simp_all
  have eq : ∑ k, net seen (gross k) cost (T k) =
      (∑ k, ∑ s ∈ T k, gross k s) - live.card := by
    simp only [net, fees, sum_sub_distrib]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [eq]
  by_cases small : live.card ≤ 1
  · have bound : (∑ k, ∑ s ∈ T k, gross k s) ≤ ∑ _k ∈ live, (2 : ℚ) := by
      unfold live
      rw [sum_filter]
      refine sum_le_sum fun k _ => ?_
      split
      · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun s _ _ => by unfold gross; split <;> norm_num).trans_eq (total k)
      · rename_i h
        simp [not_nonempty_iff_eq_empty.mp h]
    rw [sum_const, nsmul_eq_mul] at bound
    linarith only [bound, show (live.card : ℚ) ≤ 1 by exact_mod_cast small]
  · have bound : (∑ k, ∑ s ∈ T k, gross k s) ≤ ∑ k, ((T k).card : ℚ) := by
      refine sum_le_sum fun k _ => ?_
      simpa using sum_le_sum (s := T k) (fun s _ =>
        show gross k s ≤ 1 by unfold gross; split <;> norm_num)
    have cap : (∑ k, (T k).card) ≤ 3 := by
      have h : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint T :=
        fun i _ j _ => hd i j
      rw [← card_biUnion h]
      simpa using card_le_univ (univ.biUnion T)
    have large : 2 ≤ live.card := by omega
    linarith only [bound, show (∑ k, ((T k).card : ℚ)) ≤ 3 by exact_mod_cast cap,
      show (2 : ℚ) ≤ live.card by exact_mod_cast large]

theorem primal_attained : ∃ T : Fin 3 → Finset (Fin 3),
    (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ ∑ k, net seen (gross k) cost (T k) = 1 := by
  refine ⟨fun k => if k = 0 then {1, 2} else ∅, ?_⟩
  decide +kernel

/-- Every upper envelope of the allocated margins sums to at least
3/2, even without requiring that the envelope dominate Direct. -/
theorem dual_lower (x : Fin 3 → Unit → Fin 3 → ℚ) (z : Fin 3 → ℚ)
    (hx : ∀ k, Feasible seen cost (x k))
    (hz : ∀ k s, margin (gross k) (x k) s ≤ z s) : 3 / 2 ≤ ∑ s, z s := by
  have pair (k) : 1 ≤ ∑ s, if k = s then 0 else z s := by
    have bound : ∑ s, gross k s ≤
        (∑ s, if k = s then 0 else z s) + ∑ s, x k () s := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      split
      · rename_i h
        simpa [gross, h] using (hx k).1 () s
      · simpa using sub_le_iff_le_add.mp (hz k s)
    have fee : ∑ s, x k () s ≤ 1 := (hx k).2.2 ()
    linarith only [total k, bound, fee]
  have h0 := pair 0
  have h1 := pair 1
  have h2 := pair 2
  have all : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  norm_num [all] at h0 h1 h2 ⊢
  linarith

theorem dual_attained : ∃ (x : Fin 3 → Unit → Fin 3 → ℚ) (z : Fin 3 → ℚ),
    (∀ k, Feasible seen cost (x k)) ∧ (∀ s, 0 ≤ z s) ∧
    (∀ k s, margin (gross k) (x k) s ≤ z s) ∧ ∑ s, z s = 3 / 2 := by
  refine ⟨fun k _ s => gross k s / 2, fun _ => 1 / 2, ?_⟩
  decide +kernel

end Rati.Bridge.ActivationTriangle
