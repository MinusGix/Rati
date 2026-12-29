/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPrefixMarket
import Rati.LogicalInduction.UniversalFixedTests

/-!
# One quote covers any finite window

The compulsory prefix with a zero tail gives depth one today. At every
earlier date it has depth at most three, since its free coefficients
are at most one half in absolute value. This gives persistence with
gross factor four and a uniform bound for every finite ticket test.
Selling the next coefficient short shows that four is sharp on every tail.
-/

namespace Rati.LogicalInduction.Universal.Prefix

open Finset
open Rati.LogicalInduction.Universal.Dyadic (Claim atom radius radius_pos)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {i n : ℕ} {K : R} {v : World R}

/-- Reflect a coefficient vector about the proposed center and shrink
its displacement by K to remain in the set of plausible worlds. -/
theorem center_of_room (pos : 0 < K) (fixed : ∀ j < i, v j = 1 / 2)
    (room : ∀ j ≥ i, (K + 1) * |v j| ≤ K - 1) :
    Centered ((stream R).atDay i) payoff (payoff v) K := by
  intro q risk y hy
  let w : World R := K⁻¹ • ((K + 1) • v - y)
  have coeff (j) : w j = ((K + 1) * v j - y j) / K := by
    simp [w, inv_mul_eq_div]
  have equal (j) (hj : j < i) : w j = 1 / 2 := by
    rw [coeff, fixed j hj, hy.2 j hj, div_eq_iff pos.ne']
    ring
  have mem : w ∈ (stream R).atDay i := by
    refine ⟨fun j => ?_, equal⟩
    rcases lt_or_ge j i with early | free
    · rw [equal j early]
      norm_num
    have bound : |(K + 1) * v j| ≤ K - 1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < K + 1)]
      exact room j free
    have low := (abs_le.mp bound).1
    have high := (abs_le.mp bound).2
    rw [coeff, abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le]
    constructor <;> linarith [(abs_le.mp (hy.1 j)).1, (abs_le.mp (hy.1 j)).2]
  have balance : K • payoff w = (K + 1) • payoff v - payoff y := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, payoff, w, sub_eq_add_neg,
      value_smul, value_add, value_neg]
    rw [← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]
  have eq := congrArg (fun z => value z q) balance
  simp only [value_smul_left, value_sub_left] at eq
  have low := risk w mem
  rw [profit_value] at low ⊢
  linarith only [eq, mul_le_mul_of_nonneg_left low pos.le]

variable (R)

/-- The market formed by the compulsory coefficients alone. -/
noncomputable def quote (R : Type*) [Field R] (n : ℕ) : Claim → R := payoff (sample R n)

theorem daily_center (n : ℕ) :
    Centered ((stream R).atDay n) payoff (quote R n) 1 := by
  refine center_of_room zero_lt_one (possible R n).2 ?_
  intro j free
  rw [sample_apply, ite_eq_right free.not_gt]
  norm_num

/-- Freeze the quote at date n. A single depth bound then covers
every date from zero through n, independently of n. -/
theorem window_center (le : i ≤ n) :
    Centered ((stream R).atDay i) payoff (quote R n) 3 := by
  refine center_of_room (by norm_num) (fun j hj => (possible R n).2 j (hj.trans_le le)) ?_
  intro j _
  rw [sample_apply]
  split <;> norm_num

/-- Just before coefficient m is fixed, a short on that singleton
can earn twice its weight above the floor. One day later it earns
only half its weight above the same floor. -/
theorem persistsAt_iff (m : ℕ) (D : R) : PersistsAt (stream R) payoff m D ↔ 4 ≤ D := by
  constructor
  · intro keep
    let y : World R := sample R m - Finsupp.single m 1
    have head : y m = -1 := by simp [y, sample_apply]
    have other (j) (ne : j ≠ m) : y j = sample R m j := by
      simp [y, Ne.symm ne]
    have hy : y ∈ (stream R).atDay m := by
      refine ⟨fun j => ?_, fun j hj => (other j hj.ne).trans ((possible R m).2 j hj)⟩
      rcases eq_or_ne j m with rfl | ne
      · rw [head]
        norm_num
      rw [other j ne]
      exact (possible R m).1 j
    let r := radius R (m + 1)
    have pos : 0 < r := radius_pos _
    let q : Portfolio Claim R := Finsupp.single (atom m) (-1)
    have eq (z : World R) : value (payoff z) q = -(z m * r) := by
      simp [q, atom_payoff, r]
    have low (z) (hz : z ∈ (stream R).atDay m) : -r ≤ value (payoff z) q := by
      rw [eq, neg_le_neg_iff]
      exact mul_le_of_le_one_left pos.le (abs_le.mp (hz.1 m)).2
    have high (z) (hz : z ∈ (stream R).atDay (m + 1)) : value (payoff z) q ≤ -(1 / 2 * r) := by
      rw [eq, hz.2 m (Nat.lt_succ_self m)]
    have peak := keep m le_rfl _ (Nat.le_succ m) q _ _ low high y hy
    rw [eq, head] at peak
    apply le_of_mul_le_mul_right _ pos
    linarith only [peak]
  intro large i _ n hi q b B low high w hw
  have peak := centered_floor_iff.mp (window_center R hi) q b low w hw
  have cap : value (quote R n) q ≤ B := high _ (possible R n)
  have lo : b ≤ value (quote R n) q := low _ ((stream R).anti hi (possible R n))
  exact (show value (payoff w) q - b ≤ 4 * (B - b) by linarith only [peak, cap]).trans
    (mul_le_mul_of_nonneg_right large (sub_nonneg.mpr (lo.trans cap)))

theorem persists : Persists (stream R) payoff :=
  ⟨0, 4, by norm_num, (persistsAt_iff R 0 4).mpr le_rfl⟩

theorem balanced (m : ℕ) : Balanced (stream R) payoff m 4 := by
  apply balanced_of_finite_quotes
  intro ts
  let n := (ts.map Ticket.day).toFinset.sup id
  refine ⟨quote R n, fun t ht => ?_⟩
  have le : t.day ≤ n :=
    le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem ht))
  apply (t.demand_le (by norm_num)).mpr
  have peak := centered_floor_iff.mp (window_center R le) t.shares t.floor t.valid
    t.winner t.possible
  linarith only [peak]

end Rati.LogicalInduction.Universal.Prefix
