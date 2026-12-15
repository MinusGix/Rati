/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Counterfactual.SharedPremise
import Rati.Physics.Sensing

/-!
# Which conclusions should a bounded reasoner retain?

All subsets of conclusions are possible. The same message is reused across
a workload of queries. Each trial starts with an empty sensor transcript.
Queries can arrive before sensing (late sensing) or after it (early sensing).
-/

namespace Rati.Counterfactual.SharedPremise

open Physics Experiment

variable {I M : Type} [Fintype I]

/-- The total charge for the cheaper of storing each bit and buying its readings. -/
def optimum (rent : ℕ) (fee : I → ℕ) : ℕ := ∑ i, min rent (fee i)

/-- Break ties in favor of storage. -/
def keep (rent : ℕ) (fee : I → ℕ) : Finset I := Finset.univ.filter fun i => rent ≤ fee i

section
variable [Fintype M]

private theorem large_fiber (store : Finset I → M) {bits : ℕ}
    (cap : Fintype.card M ≤ 2 ^ bits) :
    ∃ m, ∃ B : Finset (Finset I), 2 ^ (Fintype.card I - bits) ≤ B.card ∧
      ∀ S ∈ B, store S = m := by
  classical
  by_cases h : bits ≤ Fintype.card I
  · have bound : Fintype.card M * 2 ^ (Fintype.card I - bits) ≤ Fintype.card (Finset I) := by
      rw [Fintype.card_finset]
      apply (Nat.mul_le_mul_right _ cap).trans
      rw [← pow_add, Nat.add_sub_of_le h]
    let : Nonempty M := ⟨store ∅⟩
    exact large_message store bound
  · exact ⟨store ∅, {∅}, by simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)], by simp⟩

private theorem charge_bound (rent bits : ℕ) (fee : I → ℕ) {D : Finset I}
    (size : D.card = Fintype.card I - bits) :
    optimum rent fee ≤ bits * rent + ∑ i ∈ D, fee i := by
  classical
  unfold optimum
  rw [← Finset.sum_compl_add_sum D]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _i ∈ Dᶜ, rent := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ ≤ bits * rent := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, size]
        exact Nat.mul_le_mul_right _ (by omega)
  · exact Finset.sum_le_sum fun _ _ => min_le_right _ _

variable [DecidableEq I]

/-- A workload specifies the number of trials for each query. All queries must
have exact answers, even if their weight in the objective happens to be zero. -/
def lateCost (rent bits : ℕ) (w price : I → ℕ) (store : Finset I → M)
    (read : M → I → Test I Bool Bool) (S : Finset I) : ℕ :=
  bits * rent + ∑ i, w i * (repaired I).spent price S (read (store S) i)

/-- The early transcript must suffice for every possible later query.
We identify the full table of answers with the set of surviving wires. -/
def earlyCost (rent bits : ℕ) (w price : I → ℕ) (store : Finset I → M)
    (read : M → Test I Bool (Finset I)) (S : Finset I) : ℕ :=
  bits * rent + (∑ i, w i) * (repaired I).spent price S (read (store S))

theorem late_lower (rent bits : ℕ) (w price : I → ℕ) (store : Finset I → M)
    (cap : Fintype.card M ≤ 2 ^ bits) (read : M → I → Test I Bool Bool)
    (ok : ∀ S i, (repaired I).conduct S (read (store S) i) = (repaired I).run i S) :
    ∃ S, optimum rent (fun i => w i * price i) ≤ lateCost rent bits w price store read S := by
  obtain ⟨m, B, big, fixed⟩ := large_fiber store cap
  obtain ⟨S, hS, D, size, _, paid⟩ :=
    (repaired I).query_witness price repaired_injective big (read m)
      (fun T hT i => by rw [← fixed T hT]; exact ok T i)
  refine ⟨S, (charge_bound rent bits _ size).trans ?_⟩
  rw [lateCost, fixed S hS]
  apply Nat.add_le_add_left
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ D))
  exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (paid i hi)

theorem early_lower (rent bits : ℕ) (w price : I → ℕ) (store : Finset I → M)
    (cap : Fintype.card M ≤ 2 ^ bits) (read : M → Test I Bool (Finset I))
    (ok : ∀ S, (repaired I).conduct S (read (store S)) = S) :
    ∃ S, optimum rent (fun i => (∑ j, w j) * price i) ≤
      earlyCost rent bits w price store read S := by
  obtain ⟨m, B, big, fixed⟩ := large_fiber store cap
  obtain ⟨S, hS, D, size, _, paid⟩ := (repaired I).recovery_witness price big (read m)
    (fun T hT => by rw [← fixed T hT]; exact ok T)
  refine ⟨S, (charge_bound rent bits _ size).trans ?_⟩
  rw [earlyCost, fixed S hS, ← Finset.mul_sum]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ paid) _

end

/-! ## Matching strategies -/

omit [Fintype I] in
theorem cache_capacity (K : Finset I) : Fintype.card (Finset ↥K) = 2 ^ K.card := by
  classical
  simp [Fintype.card_finset]

section
variable [DecidableEq I]

def cache (K S : Finset I) : Finset ↥K := S.subtype (· ∈ K)

def fetch (K : Finset I) (m : Finset ↥K) (i : I) : Test I Bool Bool :=
  if h : i ∈ K then .done (decide (⟨i, h⟩ ∈ m)) else .ask i Test.done

theorem fetch_exact (K S : Finset I) (i : I) :
    (repaired I).conduct S (fetch K (cache K S) i) = (repaired I).run i S := by
  by_cases hi : i ∈ K
  · apply Bool.eq_iff_iff.mpr
    simp [fetch, hi, conduct, cache, repaired_iff]
  · simp [fetch, hi, conduct]

private theorem partition_cost (rent : ℕ) (fee : I → ℕ) :
    (keep rent fee).card * rent + ∑ i ∈ (keep rent fee)ᶜ, fee i = optimum rent fee := by
  unfold optimum
  rw [← Finset.sum_add_sum_compl (keep rent fee)]
  congr 1
  · rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => (min_eq_left (Finset.mem_filter.mp hi).2).symm
  · apply Finset.sum_congr rfl
    intro i hi
    simp [keep] at hi
    exact (min_eq_right hi.le).symm

theorem late_attained (rent : ℕ) (w price : I → ℕ) (S : Finset I) :
    let K := keep rent (fun i => w i * price i)
    lateCost rent K.card w price (cache K) (fetch K) S =
      optimum rent (fun i => w i * price i) := by
  dsimp only [lateCost]
  rw [← partition_cost]
  congr 1
  rw [← Finset.univ_inter (keep rent (fun i => w i * price i))ᶜ, ← Finset.sum_ite_mem]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ keep rent (fun i => w i * price i) <;> simp [fetch, h, spent]

end

section
variable [LinearOrder I]

/-- With the query still unknown, read every uncached bit. -/
def recover (K : Finset I) (m : Finset ↥K) : Test I Bool (Finset I) :=
  scan Kᶜ fun U => m.map (Function.Embedding.subtype _) ∪ U

theorem recover_exact (K S : Finset I) :
    (repaired I).conduct S (recover K (cache K S)) = S := by
  rw [recover, conduct_scan, cache, Finset.subtype_map]
  ext i
  by_cases h : i ∈ K <;> simp [h, repaired_iff]

theorem early_attained (rent : ℕ) (w price : I → ℕ) (S : Finset I) :
    let K := keep rent (fun i => (∑ j, w j) * price i)
    earlyCost rent K.card w price (cache K) (recover K) S =
      optimum rent (fun i => (∑ j, w j) * price i) := by
  dsimp only [earlyCost, recover]
  rw [spent_scan, Finset.mul_sum, partition_cost]

end

end Rati.Counterfactual.SharedPremise
