/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalCardinality

/-!
# Fixing one dyadic coefficient per day

A world is a finitely supported vector of coefficients in the unit ball.
By date n, its first n entries must all equal one half. Each bitstream
pays the sum of its selected dyadic weights times these coefficients.
All claims are bounded by one. Their payoff ranges go to zero uniformly,
although every date still leaves infinitely many independent directions.
-/

namespace Rati.LogicalInduction.Universal.Prefix

open Finset
open Rati.LogicalInduction.Universal.Dyadic
  (Claim atom radius radius_pos partialPrice remainder value_remainder)

abbrev World (R : Type*) [Zero R] := ℕ →₀ R

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {i n : ℕ} {y z : World R}

omit [IsStrictOrderedRing R] in
/-- This construction has countably many worlds over a countable field. -/
theorem countable_world [Countable R] : Countable (World R) := by
  let decode (F : Finset (ℕ × R)) : World R := ∑ p ∈ F, Finsupp.single p.1 p.2
  refine Function.Surjective.countable (f := decode) fun v => ?_
  let tag (j : ℕ) := (j, v j)
  have inj : Function.Injective tag := fun _ _ eq => congrArg Prod.fst eq
  refine ⟨v.support.image tag, ?_⟩
  unfold decode
  rw [sum_image inj.injOn]
  exact v.sum_single

def stream (R : Type*) [Field R] [LinearOrder R] : WorldStream (World R) where
  atDay n := {v | (∀ j, |v j| ≤ 1) ∧ ∀ j < n, v j = 1 / 2}
  anti _ _ le _ h := ⟨h.1, fun j hj => h.2 j (hj.trans_le le)⟩

def payoff (y : World R) (x : Claim) : R :=
  value (fun j => if x j then radius R (j + 1) else 0) y

/-- Fill precisely the compulsory entries. -/
noncomputable def sample (R : Type*) [Field R] (n : ℕ) : World R :=
  ∑ j ∈ range n, Finsupp.single j (1 / 2)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sample_apply (R : Type*) [Field R] (n j : ℕ) :
    sample R n j = if j < n then 1 / 2 else 0 := by
  simp [sample, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem possible (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    sample R n ∈ (stream R).atDay n := by
  refine ⟨fun j => ?_, fun j hj => by rw [sample_apply, ite_eq_left hj]⟩
  rw [sample_apply]
  split <;> norm_num

theorem live (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    ((stream R).atDay n).Nonempty := ⟨_, possible R n⟩

theorem empty_limit (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (stream R).limit = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv => ?_
  let k := v.support.sup id + 1
  have fixed := ((stream R).limit_subset (k + 1) hv).2 k (Nat.lt_succ_self k)
  have mem : k ∈ v.support := Finsupp.mem_support_iff.mpr (by rw [fixed]; norm_num)
  exact (Nat.lt_succ_self _).not_ge (le_sup (f := id) mem)

section Series
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem atom_payoff (y : World R) (k : ℕ) :
    payoff y (atom k) = y k * radius R (k + 1) := by
  rw [payoff, ← value_single_left k (radius R (k + 1))]
  refine congrArg (fun p => value p y) ?_
  funext j
  by_cases h : j = k
  · simp [h, atom]
  simp [atom, Ne.symm h]

theorem partial_payoff (y : World R) (x : Claim) (n : ℕ) :
    partialPrice (payoff y) x n =
      ∑ j ∈ range n, y j * if x j then radius R (j + 1) else 0 := by
  unfold partialPrice
  refine sum_congr rfl fun j _ => ?_
  rw [atom_payoff]
  split <;> simp

end Series

private theorem total (n : ℕ) :
    ∑ i ∈ range n, radius R (i + 1) = 1 - radius R n := by
  cases n with
  | zero => simp [radius]
  | succ n => exact Rati.Math.sum_half_pow_succ n

/-- Every plausible world obeys the same subseries tail bound. -/
theorem tail (hy : y ∈ (stream R).atDay i) (x : Claim) (n : ℕ) :
    |value (payoff y) (remainder R x n)| ≤ radius R n := by
  let m := max n (y.support.sup id + 1)
  have le : n ≤ m := le_max_left ..
  have cover : y.support ⊆ range m := fun j hj =>
    mem_range.mpr ((Nat.lt_succ_of_le (le_sup (f := id) hj)).trans_le (le_max_right ..))
  let f (j : ℕ) := y j * if x j then radius R (j + 1) else 0
  have eq : payoff y x = ∑ j ∈ range m, f j :=
    y.sum_of_support_subset cover (fun j r => r * if x j then radius R (j + 1) else 0)
      (fun _ _ => zero_mul _)
  rw [value_remainder, eq, partial_payoff, ← sum_range_add_sum_Ico f le, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g := fun j => radius R (j + 1)) ?_) ?_
  · intro j _
    have pos := radius_pos (R := R) (j + 1)
    unfold f
    split
    · rw [abs_mul, abs_of_pos pos]
      exact mul_le_of_le_one_left pos.le (hy.1 j)
    simpa using pos.le
  have all := sum_range_add_sum_Ico (fun j => radius R (j + 1)) le
  rw [total, total] at all
  linarith only [all, radius_pos (R := R) m]

theorem unit (hy : y ∈ (stream R).atDay i) (x : Claim) : |payoff y x| ≤ 1 := by
  simpa [value_remainder, partialPrice, radius] using tail hy x 0

/-- All coordinates have the same modulus of resolution. -/
theorem width (hy : y ∈ (stream R).atDay n) (hz : z ∈ (stream R).atDay n) (x : Claim) :
    |payoff y x - payoff z x| ≤ 2 * radius R n := by
  have eq : partialPrice (payoff y) x n = partialPrice (payoff z) x n := by
    rw [partial_payoff, partial_payoff]
    refine sum_congr rfl fun j hj => ?_
    rw [hy.2 _ (mem_range.mp hj), hz.2 _ (mem_range.mp hj)]
  have left := tail hy x n
  have right := tail hz x n
  rw [value_remainder, eq] at left
  rw [value_remainder, abs_sub_comm] at right
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add left right)

end Rati.LogicalInduction.Universal.Prefix
