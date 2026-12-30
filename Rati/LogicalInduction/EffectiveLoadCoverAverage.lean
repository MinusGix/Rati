/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoad

/-!
# Finite averages from tests by nonnegative vectors

Given a finite list of target coordinates, suppose every nonnegative
linear functional can attain at least its target on some allowed row.
Choose successive rows by testing against the accumulated positive
deficits. The sum of squared positive deficits grows at most linearly.
Thus a finite average of rows simultaneously beats any strictly smaller
targets. The rows may come from an arbitrary set.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset

variable {ι α R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- No nonnegative combination of coordinates strictly separates the
target from every allowed row. -/
def RowTest (S : Finset ι) (live : α → Prop) (f : α → ι → R) (t : ι → R) : Prop :=
  ∀ x : ι → R, (∀ i ∈ S, 0 ≤ x i) →
    ∃ p : α, live p ∧ ∑ i ∈ S, x i * (t i - f p i) ≤ 0

namespace RowTest

variable {S : Finset ι} {live : α → Prop} {f : α → ι → R} {t b : ι → R}

private theorem le_one (test : RowTest S live f t)
    (unit : ∀ p, live p → ∀ i ∈ S, 0 ≤ f p i ∧ f p i ≤ 1)
    {i : ι} (hi : i ∈ S) : t i ≤ 1 := by
  classical
  obtain ⟨p, hp, bound⟩ := test (fun j => if i = j then 1 else 0)
    (fun _ _ => by split <;> simp)
  have h : t i - f p i ≤ 0 := by simpa [ite_mul, hi] using bound
  exact (sub_nonpos.mp h).trans (unit p hp i hi).2

private theorem step (z d : R) (lo : -1 ≤ d) (hi : d ≤ 1) :
    (max 0 (z + d)) ^ 2 ≤ (max 0 z) ^ 2 + 2 * (max 0 z * d) + 1 := by
  have small : d ^ 2 ≤ 1 := by
    have h := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1 + d by linarith only [lo])
    linarith only [h]
  calc
    _ ≤ (max 0 z + d) ^ 2 := by
      rcases le_total (z + d) 0 with neg | pos
      · rw [max_eq_left neg]
        simpa using sq_nonneg (max 0 z + d)
      rw [max_eq_right pos]
      exact pow_le_pow_left₀ pos (add_le_add_left (le_max_right _ _) d) 2
    _ = (max 0 z) ^ 2 + 2 * (max 0 z * d) + d ^ 2 := by ring
    _ ≤ _ := add_le_add_right small _

/-- A bound for every sample size, including the empty sample. Repetitions
are allowed and are counted with their multiplicity. -/
theorem potential (test : RowTest S live f t) (nn : ∀ i ∈ S, 0 ≤ t i)
    (unit : ∀ p, live p → ∀ i ∈ S, 0 ≤ f p i ∧ f p i ≤ 1) (n : ℕ) :
    ∃ p : Fin n → α, (∀ j, live (p j)) ∧
      ∑ i ∈ S, (max 0 ((n : R) * t i - ∑ j, f (p j) i)) ^ 2 ≤ (n : R) * S.card := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp, bound⟩ := ih
    let z (i : ι) := (n : R) * t i - ∑ j, f (p j) i
    let x (i : ι) := max 0 (z i)
    obtain ⟨q, hq, gain⟩ := test x (fun _ _ => le_max_left _ _)
    let p' : Fin (n + 1) → α := Fin.cons q p
    have ok (j : Fin (n + 1)) : live (p' j) := by
      refine Fin.cases ?_ (fun k => ?_) j
      · exact hq
      simpa [p'] using hp k
    refine ⟨p', ok, ?_⟩
    calc
      _ ≤ ∑ i ∈ S, (x i ^ 2 + 2 * (x i * (t i - f q i)) + 1) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨flo, fhi⟩ := unit q hq i hi
        have eq : ((n + 1 : ℕ) : R) * t i - ∑ j, f (p' j) i = z i + (t i - f q i) := by
          simp [p', z, Fin.sum_univ_succ]
          ring
        rw [eq]
        exact step (z i) (t i - f q i) (by linarith only [nn i hi, fhi])
          (by linarith only [test.le_one unit hi, flo])
      _ ≤ _ := by
        change ∑ i ∈ S, x i ^ 2 ≤ (n : R) * S.card at bound
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
          Nat.cast_succ]
        linarith only [bound, gain]

/-- A coordinatewise error tolerance of `t i - b i` suffices if its
square times the sample size is at least the number of coordinates. -/
theorem average (test : RowTest S live f t) (nn : ∀ i ∈ S, 0 ≤ t i)
    (unit : ∀ p, live p → ∀ i ∈ S, 0 ≤ f p i ∧ f p i ≤ 1)
    (lower : ∀ i ∈ S, b i ≤ t i) (n : ℕ)
    (large : ∀ i ∈ S, (S.card : R) ≤ n * (t i - b i) ^ 2) :
    ∃ p : Fin n → α, (∀ j, live (p j)) ∧ ∀ i ∈ S, n * b i ≤ ∑ j, f (p j) i := by
  obtain ⟨p, hp, bound⟩ := test.potential nn unit n
  refine ⟨p, hp, fun i hi => ?_⟩
  have sq : (max 0 ((n : R) * t i - ∑ j, f (p j) i)) ^ 2 ≤ (n * (t i - b i)) ^ 2 := by
    calc
      _ ≤ (n : R) * S.card :=
        (single_le_sum (f := fun k => (max 0 ((n : R) * t k - ∑ j, f (p j) k)) ^ 2)
          (fun _ _ => sq_nonneg _) hi).trans bound
      _ ≤ (n : R) * (n * (t i - b i) ^ 2) :=
        mul_le_mul_of_nonneg_left (large i hi) (Nat.cast_nonneg n)
      _ = _ := by ring
  have gap := (le_max_right _ _).trans (le_of_sq_le_sq sq
    (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (lower i hi))))
  linarith only [gap]

/-- Strict slack on each coordinate gives a finite equal-weight witness.
The Archimedean hypothesis only enters in choosing the sample size. -/
theorem exists_average [Archimedean R] (test : RowTest S live f t)
    (nn : ∀ i ∈ S, 0 ≤ t i)
    (unit : ∀ p, live p → ∀ i ∈ S, 0 ≤ f p i ∧ f p i ≤ 1)
    (lower : ∀ i ∈ S, b i < t i) :
    ∃ n : ℕ, 0 < n ∧ ∃ p : Fin n → α, (∀ j, live (p j)) ∧
      ∀ i ∈ S, n * b i ≤ ∑ j, f (p j) i := by
  choose m hm using fun i => exists_nat_gt ((S.card : R) / (t i - b i) ^ 2)
  refine ⟨S.sup m + 1, Nat.succ_pos _, test.average nn unit
    (fun i hi => (lower i hi).le) _ (fun i hi => ?_)⟩
  apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr (lower i hi)))).mp
  exact (hm i).le.trans (Nat.cast_le.mpr ((Finset.le_sup hi).trans (Nat.le_succ _)))

end RowTest

end Rati.LogicalInduction.Universal.Effective.Load
