/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.CoordinateBit

/-!
# Sampling just one random coordinate

Selecting a single coordinate creates dependence between the sample
counts. Keeping the constant and linear terms of a product is enough
for the simultaneous bound.
-/

noncomputable section
namespace Rati.Learning.Coordinate
open Real Set

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] (α : ProbDist I ℝ)
  (K : Channel Bool Y ℝ)

omit [Fintype I] in
theorem linear_terms (x d : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hd : ∀ i, 0 ≤ d i)
    (s : Finset I) :
    (∏ i ∈ s, x i) + ∑ i ∈ s, d i * ∏ j ∈ s.erase i, x j ≤
    ∏ i ∈ s, (x i + d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a : (∑ k ∈ s, d k * ∏ j ∈ (insert i s).erase k, x j) =
        x i * ∑ k ∈ s, d k * ∏ j ∈ s.erase k, x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have ne : k ≠ i := ne_of_mem_of_not_mem hk hi
      rw [Finset.erase_insert_of_ne ne.symm,Finset.prod_insert
        (fun h => hi (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.erase_insert hi,
      Finset.prod_insert hi,a]
    have nn : 0 ≤ ∑ k ∈ s, d k * ∏ j ∈ s.erase k, x j :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (Finset.prod_nonneg fun j _ => hx j)
    linarith only [mul_le_mul_of_nonneg_left ih (add_nonneg (hx i) (hd i)),
      mul_nonneg (hd i) nn]

theorem mixture (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, x i ≤ y i) :
    (∑ i, α i * (y i * ∏ j ∈ Finset.univ.erase i, x j)) ≤
      ∏ i, (x i + α i * (y i - x i)) := by
  refine le_trans ?_ (linear_terms x (fun i => α i * (y i - x i)) hx
    (fun i => mul_nonneg (α.nonneg i) (sub_nonneg.mpr (hy i))) _)
  have a : ∏ i, x i = ∑ i, α i * ∏ j, x j := (α.expect_const _).symm
  rw [a,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
  exact le_of_eq (by ring)

/-- A single observation supplies a random index and the result
of measuring only the bit at that index. -/
def sample : Channel (I → Bool) (I × Y) ℝ where
  kernel θ := {
    prob := fun z => α z.1 * K (θ z.1) z.2
    nonneg := fun z => mul_nonneg (α.nonneg _) ((K _).nonneg _)
    sum_eq_one := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,ProbDist.sum_eq_one,mul_one] }

def factor (i : I) := 1 - α i * (1 - retention K)

omit [DecidableEq I] in
theorem factor_range (i : I) : factor α K i ∈ Icc (0 : ℝ) 1 := by
  have m := retention_range K
  unfold factor
  constructor
  · linarith only [α.le_one i,mul_nonneg (α.nonneg i) m.1]
  exact sub_le_self _ (mul_nonneg (α.nonneg i) (sub_nonneg.mpr m.2))

def potential (q : I → ℝ) (u : I → Bool → ℝ) := ∏ i, value (q i) (u i)

def update (u : I → Bool → ℝ) (i : I) (y : Y) :=
  Function.update u i (observe K (u i) y)

variable {q : I → ℝ} {u : I → Bool → ℝ}

omit [Fintype I] in
theorem update_nonneg (hu : ∀ i b, 0 ≤ u i b) (i : I) (y : Y) :
    ∀ j b, 0 ≤ update K u i y j b := by
  intro j b
  by_cases e : j = i
  · subst j
    rw [update,Function.update_self]
    exact posterior K (hu _) y b
  rw [update,Function.update_of_ne e]
  exact hu j b

theorem step (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (hu : ∀ i b, 0 ≤ u i b) :
    (∑ i, α i * ∑ y, potential q (update K u i y)) ≤
      potential (fun i => q i * factor α K i) u := by
  let x := fun i => value (q i) (u i)
  let z := fun i => value (q i * retention K) (u i)
  have hx (i) : 0 ≤ x i := value_nonneg (hu i) (hq i)
  have hz (i) : x i ≤ z i := by
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hq i).1 (retention_range K).2) (uncertainty_nonneg (hu i))
  have avg (i) : value (q i * factor α K i) (u i) = x i + α i * (z i - x i) := by
    unfold x z value factor
    ring
  simp only [potential,avg]
  refine le_trans ?_ (mixture α x z hx hz)
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (α.nonneg i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (average_value K (hu i) (hq i).1) (Finset.prod_nonneg fun j _ => hx j))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => value (q j) (update K u i y j)) (Finset.mem_univ i),update,Function.update_self]
  apply le_of_eq
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

end Rati.Learning.Coordinate
