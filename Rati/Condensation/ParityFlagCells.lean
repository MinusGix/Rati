/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagSaturation

/-!
# Charges at equality

The silent event is a rectangle. When a reader bears the entire
intersection charge, each opposite flag carries a minority label
throughout the table, including outside the intersection.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace Labeling

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] (T : Labeling n I J S)

theorem marked_pos {i : I} (hi : T.E.marked i = true) : 0 < T.marked i := by
  change 0 < T.x.marginal.p i * T.E.majority i / T.E.size
  rw [T.E.majority_eq,hi,ite_eq_left rfl,mul_one]
  exact div_pos (T.x.marginal.pos i) T.posX

theorem marked_mass (i : I) :
    (T.cond i).mass T.E.swap.marked true = T.E.chance i := by
  apply Finset.sum_congr rfl
  intro j _
  rw [T.E.swap.majority_eq]
  cases T.E.swap.marked j <;> simp [cond]

theorem silent_iff (exact_union : T.E.error = 0) (i : I) (j : J) :
    T.label i j = T.z ↔ T.E.marked i = false ∧ T.E.swap.marked j = false := by
  have q := expect_zero T.E.P (f := fun w => |T.E.d w - T.E.union w|)
    (fun _ => abs_nonneg _) exact_union (T.law.pos (i,j))
  rw [abs_eq_zero,sub_eq_zero,RareEvent.union,T.E.majority_eq,T.E.swap.majority_eq] at q
  classical
  have t : T.E.d (i,j) = if T.label i j = T.z then 0 else 1 := by
    by_cases a : T.s (i,j) = T.z <;> simp [E,RareEvent.away,label,a]
  rw [t] at q
  by_cases b : T.label i j = T.z <;> cases r : T.E.marked i <;> cases c : T.E.swap.marked j <;>
    simp [b,r,c] at q ⊢

theorem pays_flag (exact_union : T.E.error = 0)
    (all : T.charged = T.E.size * T.E.swap.size) (i : I) (j : J)
    (hj : T.E.swap.marked j = true) :
    T.prob i (T.label i j) ≤ 1 / 2 := by
  classical
  cases a : T.E.marked i with
  | false =>
    have z : T.label i j ≠ T.z := fun eq => Bool.false_ne_true
      (((T.silent_iff exact_union i j).mp eq).2.symm.trans hj)
    have b : T.prob i (T.label i j) + T.prob i T.z ≤ 1 := by
      rw [prob,prob,Law.mass,Law.mass,← Finset.sum_add_distrib,← (T.cond i).p.sum_eq_one]
      apply Finset.sum_le_sum
      intro k _
      by_cases eq : T.label i k = T.label i j
      · simp [eq,z]
      · by_cases f : T.label i k = T.z <;> simp [eq,f,z.symm,(T.cond i).p.nonneg]
    have small : ¬ 1 / 2 ≤ T.E.freq i := by
      simpa only [RareEvent.marked,decide_eq_false_iff_not] using a
    rw [T.prob_z] at b
    linarith
  | true =>
    have eq : T.marked.expect T.fraction = 1 := by
      apply mul_left_cancel₀ (mul_pos T.posX T.posY).ne'
      rw [mul_one]
      exact all
    have e := expect_one T.marked (fun k => (T.fraction_mem k).2) eq (T.marked_pos a)
    have g := expect_one T.swap.marked (fun k => (T.pay_mem i k).2) e (T.swap.marked_pos hj)
    exact of_not_not fun bad => by
      unfold label at bad
      rw [pay,ite_eq_right bad] at g
      exact zero_ne_one g

end Labeling
end Rati.Condensation.NoisyParity.Masks.Weak
