/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchTarget

/-!
# Charging repeated preview maturities only once

At date i the visible prefix has length i + a i. Among dates with one
maturity the latest has the shortest preview. Its geometric weight
dominates the entire group up to a factor of 1 / (1 − q). The preview
lengths and the maturity dates may both be nonmonotone.
-/

namespace Rati.LogicalInduction.Branching.Preview

open Finset Universal

variable {a : ℕ → ℕ}

/-- Last date with visible prefix of length t. The default on unused
maturities is zero. -/
def latest (a : ℕ → ℕ) (t : ℕ) := Nat.findGreatest (fun i => i + a i = t) t

theorem latest_le (t : ℕ) : latest a t ≤ t := Nat.findGreatest_le _

theorem latest_spec (i : ℕ) :
    latest a (i + a i) + a (latest a (i + a i)) = i + a i :=
  Nat.findGreatest_spec (P := fun j => j + a j = i + a i) (Nat.le_add_right i _) rfl

theorem le_latest (i : ℕ) : i ≤ latest a (i + a i) :=
  Nat.le_findGreatest (P := fun j => j + a j = i + a i) (Nat.le_add_right i _) rfl

theorem latest_fixed (i : ℕ) :
    latest a (latest a (i + a i) + a (latest a (i + a i))) = latest a (i + a i) := by
  rw [latest_spec]

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {q : R} {g : ℕ → R}

private theorem geometric (nn : 0 ≤ q) (small : q < 1) (n : ℕ) :
    (∑ i ∈ range n, q ^ i) ≤ 1 / (1 - q) := by
  have pos := sub_pos.mpr small
  induction n with
  | zero => rw [sum_range_zero]; positivity
  | succ n ih =>
    rw [sum_range_succ', pow_zero]
    simp_rw [pow_succ]
    rw [← sum_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right ih nn) le_rfl).trans_eq ?_
    field_simp
    ring

/-- Every preview group contributes at most a geometric multiple of its
latest term. The representative may lie outside the finite sample. -/
theorem sum_latest_le (a : ℕ → ℕ) (nn : 0 ≤ q) (small : q < 1) (s : Finset ℕ) :
    (∑ i ∈ s, q ^ a i) ≤
      1 / (1 - q) * ∑ j ∈ s.image (fun i => latest a (i + a i)), q ^ a j := by
  let f := fun i => latest a (i + a i)
  have maps (i) (hi : i ∈ s) : f i ∈ s.image f := mem_image_of_mem f hi
  rw [← sum_fiberwise_of_maps_to maps, mul_sum]
  refine sum_le_sum fun j _ => ?_
  let group := s.filter fun i => f i = j
  have age {i : ℕ} (hi : i ∈ group) : i ≤ j ∧ a i = j - i + a j := by
    have eq : latest a (i + a i) = j := (mem_filter.mp hi).2
    have mature := latest_spec (a := a) i
    have older := le_latest (a := a) i
    rw [eq] at mature older
    exact ⟨older, by omega⟩
  have within : group ⊆ range (j + 1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (age hi).1)
  calc
    _ = ∑ i ∈ group, q ^ (j - i) * q ^ a j := by
      exact sum_congr rfl fun i hi => by rw [(age hi).2, pow_add]
    _ ≤ ∑ i ∈ range (j + 1), q ^ (j - i) * q ^ a j :=
      sum_le_sum_of_subset_of_nonneg within fun _ _ _ => by positivity
    _ ≤ _ := by
      have rev := sum_range_reflect (fun i => q ^ i) (j + 1)
      rw [Nat.add_sub_cancel] at rev
      rw [← sum_mul, rev]
      exact mul_le_mul_of_nonneg_right (geometric nn small _) (by positivity)

/-- It suffices to bound the charges on the last date for each maturity.
There is no Archimedean assumption or restriction on the preview lengths. -/
theorem cost_of_latest_geometric (nn : 0 ≤ q) (small : q < 1) (cost : FiniteCost g)
    (bound : ∀ i, latest a (i + a i) = i → q ^ a i ≤ g i) :
    FiniteCost (fun i => q ^ a i) := by
  obtain ⟨B, cap⟩ := cost.2
  refine ⟨fun i => by positivity, 1 / (1 - q) * B, fun n => ?_⟩
  refine (sum_latest_le a nn small (range n)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (sub_nonneg.mpr small.le))
  let dates := (range n).image fun i => latest a (i + a i)
  obtain ⟨m, inside⟩ := exists_nat_subset_range dates
  calc
    _ ≤ ∑ j ∈ dates, g j := by
      refine sum_le_sum fun j hj => bound j ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact latest_fixed i
    _ ≤ ∑ j ∈ range m, g j :=
      sum_le_sum_of_subset_of_nonneg inside fun i _ _ => cost.1 i
    _ ≤ B := cap m

/-- At the branching rate 1/4, charging only the latest dates costs
at most a factor 4/3 in the bound on total preview weight. -/
theorem cost_of_latest (cost : FiniteCost g)
    (bound : ∀ i, latest a (i + a i) = i → (1 / 4 : R) ^ a i ≤ g i) :
    FiniteCost (fun i => (1 / 4 : R) ^ a i) :=
  cost_of_latest_geometric (by norm_num) (by norm_num) cost bound

end Rati.LogicalInduction.Branching.Preview
