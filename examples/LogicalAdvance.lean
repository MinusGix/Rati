/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMixedFree
import Rati.LogicalInduction.EffectiveHandoffFinite
import Rati.LogicalInduction.EffectiveHandoffCeilingCost

/-!
# Advance trades and the timing of precise observations

Allow a trade reaching twice today's date. If only powers of two
get this privilege, separate readers can always be protected. If
all dates get it, two private bits of increasing depth suffice to
defeat every market. Making just one bit shallow between powers of
two restores protection against separate readers.

Changing the quantifier over readers reverses the safe answer on
the sparse calendar. One reader there can defeat all markets with
countably many partners, each with its own fixed finite horizon.
-/

namespace Rati.LogicalInduction.Universal.Effective.Examples.Advance

open OpenFrontier Corner Reader Finset

def sparse (n : ℕ) := if 2 ^ n.log2 = n then 2*n else n
def daily (n : ℕ) := 2*n
def depth (n : ℕ) := if 2 ^ n.log2 = n then n else 0

#guard (Calendar.prior sparse 16 16).card == 1
#guard (Calendar.prior daily 16 16).card == 8
#guard (Calendar.prior (Mixed.effective daily depth id 1) 16 16).card == 1

theorem same_reach (k : ℕ) : sparse (2^k) = daily (2^k) ∧
    k < sparse (2^k) - 2^k := by
  simp only [sparse, Nat.log2_two_pow, ite_true, daily]
  have : k < 2^k := Nat.lt_two_pow_self
  exact ⟨trivial, by omega⟩

private theorem next {i j : ℕ} (a : 2 ^ i.log2 = i) (b : 2 ^ j.log2 = j)
    (lt : i < j) : 2*i ≤ j := by
  have ex : i.log2 < j.log2 := by
    by_contra! le
    have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) ex
  rw [pow_succ, a, b] at this
  omega

theorem one_open (n : ℕ) : (Calendar.prior sparse n n).card ≤ 1 := by
  have obs (i : ℕ) (hi : i ∈ Calendar.prior sparse n n) :
      i < n ∧ 2 ^ i.log2 = i ∧ n ≤ 2*i := by
    obtain ⟨lt, h⟩ := mem_filter.mp hi
    rw [mem_range] at lt
    unfold sparse at h
    split at h <;> omega
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨il, a, iu⟩ := obs i hi
  obtain ⟨jl, b, ju⟩ := obs j hj
  exact le_antisymm (le_of_not_gt fun lt => il.not_ge (ju.trans (next b a lt)))
    (le_of_not_gt fun lt => jl.not_ge (iu.trans (next a b lt)))

theorem sparse_today (n : ℕ) : n ≤ sparse n := by unfold sparse; split <;> omega

theorem sparse_safe : Relay.Protects sparse :=
  (Relay.protects_iff sparse_today).mpr ⟨1, one_open⟩

theorem sparse_long : ¬ Handoff.Limited sparse := by
  rintro ⟨H, bound⟩
  have many := (same_reach H).2
  have small := bound (2^H)
  omega

/-- An arbitrary countable population sharing the sparse calendar is
safe. Replace all but one reader by readers with individual finite
horizons. Now the distinction between finite and countable matters. -/
theorem sparse_fork :
    Calendar.Overlap sparse ∧ Relay.Protects sparse ∧ Handoff.FiniteProtects sparse ∧
    ¬ Handoff.Protects sparse ∧ Handoff.Minimal sparse :=
  ⟨⟨1, one_open⟩, sparse_safe, (Handoff.finite_iff sparse_today).mpr ⟨1, one_open⟩,
    (Handoff.protects_iff sparse_today).not.mpr sparse_long,
    (Handoff.minimal_iff sparse_today).mpr sparse_long⟩

open Handoff in
/-- Include both principals and the first million helpers. Skip helper
one million. All later helpers can be included or left out. -/
theorem missing_helper (S : Set Person) (gap : Ceiling.FirstGap S 1000000) :
    let many := long_iff.mpr sparse_long
    Ceiling.Feasible many S 2000 ∧ ¬ Ceiling.Feasible many S 87 := by
  let many := long_iff.mpr sparse_long
  have cap := gap.upper many (by norm_num : (1 : ℚ) ≤ 1000) (by norm_num)
  norm_num at cap
  refine ⟨cap, fun low => ?_⟩
  have := gap.lower low
  norm_num at this

theorem daily_wide : ¬ Calendar.Overlap daily := by
  rintro ⟨K, bound⟩
  let m := K+1
  have sub : Ico m (2*m) ⊆ Calendar.prior daily (2*m) (2*m) := by
    intro i hi
    obtain ⟨lo, lt⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr lt, Nat.mul_le_mul_left _ lo⟩
  have := (card_le_card sub).trans (bound _)
  rw [Nat.card_Ico] at this
  unfold m at this
  omega

theorem daily_pair : ∃ d : Relay.Pair daily, d.Wins id id ∧ d.Uniform id id :=
  Relay.attack daily_wide

/-- Restricting one private observation changes the answer on the daily calendar. -/
theorem daily_sparse_safe : Mixed.Protects daily depth id := by
  apply Mixed.sufficient (fun n => by unfold daily; omega)
  refine ⟨1, 1, fun n => le_trans (card_le_card ?_) (one_open n)⟩
  intro i hi
  obtain ⟨lt, le, yes, _⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨lt, ?_⟩
  unfold sparse
  unfold depth at yes
  split at yes
  next eq => simpa only [eq, ite_true] using (show n ≤ 2*i from le)
  omega

/-- On the very same observations, pooling both answers before trading
or removing the listing limits both let readers defeat every market. -/
theorem daily_sparse_gap :
    Spread.Feed.Wins bits bitPayoff (Spread.Digit.observe depth id) id ∧
    ¬ Mixed.Free depth id := by
  have high : ¬ BddAbove (Set.range fun i => min (depth i) (id i)) := by
    rintro ⟨M, cap⟩
    have le : min (depth (2^M)) (id (2^M)) ≤ M := cap (Set.mem_range_self _)
    simp only [depth, Nat.log2_two_pow, ite_true, id, min_self] at le
    exact Nat.lt_two_pow_self.not_ge le
  exact ⟨Spread.Digit.wins cap base_unit fresh.zero high, Mixed.free_iff.not.mpr high⟩

end Rati.LogicalInduction.Universal.Effective.Examples.Advance
