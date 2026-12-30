/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalCardinalityDyadic

/-!
# Rational values for all binary subseries force finite support

If nonzero coefficients occur arbitrarily late, thin them so that
each dominates twice the tail allowance at the next selected index.
Reading just those bits then gives an injection of Cantor space into
the rationals. The coefficients may have either sign.
-/

namespace Rati.LogicalInduction.Universal.Dyadic

open Finset

private theorem spaced {a : ℕ → ℚ} (M : ℚ) (often : ∀ n, ∃ i ≥ n, a i ≠ 0) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n, 2 * (M * radius ℚ (s (n+1))) < |a (s n)| := by
  have pos : 0 < 2 * |M| + 1 := by positivity
  have step (i : ℕ) (nz : a i ≠ 0) :
      ∃ j > i, a j ≠ 0 ∧ 2 * (M * radius ℚ j) < |a i| := by
    obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (div_pos (abs_pos.mpr nz) pos)
      (show (1/2 : ℚ) < 1 by norm_num)
    obtain ⟨j, hj, hit⟩ := often (max (i+1) n)
    obtain ⟨later, after⟩ := max_le_iff.mp hj
    have dec : radius ℚ j ≤ radius ℚ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) after
    refine ⟨j, later, hit, ?_⟩
    rw [← mul_assoc]
    exact (mul_le_mul (by linarith [le_abs_self M]) dec (radius_pos _).le pos.le).trans_lt
      ((lt_div_iff₀' pos).mp small)
  choose! next later hit small using step
  obtain ⟨first, _, start⟩ := often 0
  let s : ℕ → ℕ := Nat.rec first fun _ i => next i
  have nz (n : ℕ) : a (s n) ≠ 0 := by
    induction n with
    | zero => exact start
    | succ n ih => exact hit _ ih
  exact ⟨s, strictMono_nat_of_lt_succ fun n => later _ (nz n), fun n => small _ (nz n)⟩

/-- A uniform dyadic error bound on all binary selections rules out
infinitely many nonzero coefficients, even if they are signed. -/
theorem eventually_zero {a : ℕ → ℚ} {p : Claim → ℚ} {M : ℚ}
    (tail : ∀ (x : Claim) (n : ℕ),
      |p x - ∑ i ∈ range n, (if x i then a i else 0)| ≤ M * radius ℚ n) :
    ∃ N : ℕ, ∀ i ≥ N, a i = 0 := by
  classical
  by_contra! often
  obtain ⟨s, inc, gap⟩ := spaced M often
  let code (x : Claim) : Claim := fun i => decide (∃ j, s j = i ∧ x j = true)
  have hit (x : Claim) (j : ℕ) : code x (s j) = x j := by
    simp [code, inc.injective.eq_iff]
  let part (x : Claim) (n : ℕ) := ∑ j ∈ range n, if x j then a (s j) else 0
  have error (x : Claim) (n : ℕ) :
      |p (code x) - part x n| ≤ M * radius ℚ (s n) := by
    have sub : (range n).image s ⊆ range (s n) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (inc (mem_range.mp hj))
    have eq : (∑ i ∈ range (s n), if code x i then a i else 0) = part x n := by
      rw [← sum_subset sub, sum_image inc.injective.injOn]
      · simp only [hit, part]
      intro i hi miss
      refine ite_eq_right fun active => ?_
      obtain ⟨j, rfl, _⟩ := of_decide_eq_true active
      exact miss (mem_image_of_mem s (mem_range.mpr (inc.lt_iff_lt.mp (mem_range.mp hi))))
    rw [← eq]
    exact tail _ _
  have inj : Function.Injective (p ∘ code) := by
    intro x y eq
    change p (code x) = p (code y) at eq
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have prior : part x n = part y n := by
        exact sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]
      have near := abs_sub_le (part x (n+1)) (p (code x)) (part y (n+1))
      rw [abs_sub_comm _ (p (code x))] at near
      have ey := error y (n+1)
      rw [← eq] at ey
      have small : |part x (n+1) - part y (n+1)| < |a (s n)| := by
        linarith only [near, error x (n+1), ey, gap n]
      have more (z : Claim) : part z (n+1) = part z n + if z n then a (s n) else 0 :=
        sum_range_succ ..
      rw [more, more, prior, add_sub_add_left_eq_sub] at small
      cases hx : x n <;> cases hy : y n
      · rfl
      · simp [hx, hy] at small
      · simp [hx, hy] at small
      · rfl
  have countQ : Countable ℚ := by
    have pair : Function.Injective (fun r : ℚ => (r.num, r.den)) :=
      fun _ _ h => Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact pair.countable
  have count : Countable Claim := inj.countable
  obtain ⟨f, surj⟩ := exists_surjective_nat Claim
  obtain ⟨n, eq⟩ := surj (fun i => !(f i i))
  exact (Bool.not_eq_self _).mp (congrFun eq n).symm

end Rati.LogicalInduction.Universal.Dyadic
