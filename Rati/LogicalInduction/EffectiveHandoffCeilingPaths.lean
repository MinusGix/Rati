/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCeilingMarket

/-!
# Approximating a reference path by deletion markets

A reference market permits purchases by the lead reader in every
block. A market protecting all but helper k can copy this reference
for as long as the lead capital is small and stage k has not been
reached. As k increases every row eventually agrees exactly.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable {many : Long h} {p : Person} {w : State} {H : ℚ}

def Reference (many : Long h) (Q : Prices) :=
  ∀ r, let q := play many Q r
       Principals.Start false (q.tape Q 0)

theorem reference (many : Long h) : ∃ Q : Prices, UnitPrices Q ∧ Reference many Q :=
  Principals.opening_market many false

theorem near (many : Long h) (prices : UnitPrices Q) (k : ℕ) (H : ℚ) :
    ∃ P : Prices, UnitPrices P ∧ (∀ r, Plan k H (play many P r) P) ∧
      ∀ n, (∀ j ≤ n, Omission.Matches many (want k H) Q j) → P n = Q n := by
  obtain ⟨P, legal, follow, set⟩ := Omission.track many prices (want k H)
    (fun ok hi prices => choose k H ok hi prices)
  exact ⟨P, legal, fun r => Plan.of_want (set r), follow⟩

def height (k : ℕ) : ℚ := k.sqrt + (1 : ℚ)

theorem height_pos (k : ℕ) : 1 ≤ height k := by unfold height; simp

theorem height_size (k : ℕ) : (k : ℚ) ≤ height k ^ 2 := by
  rw [height, sq]
  exact_mod_cast (Nat.lt_succ_sqrt k).le

theorem Reference.eventual (ref : Reference many Q) (n : ℕ) :
    ∃ N, ∀ k > N, ∀ j ≤ n, Omission.Matches many (want k (height k)) Q j := by
  choose bound large using fun r => exists_nat_gt ((play many Q r).money.gross .left ^ 2)
  let top (r : ℕ) := max (play many Q r).stage (bound r)
  refine ⟨(range (n+1)).sup top, fun k big j le x act => ?_⟩
  let q := play many Q x.1
  have hit : x.1 ∈ range (n+1) := by
    have lo : x.1 ≤ q.day := (growing many Q).id_le x.1
    exact mem_range.mpr (Nat.lt_succ_of_le (lo.trans (((q.later x.2).trans_eq act.2).trans le)))
  have lt : top x.1 < k := (le_sup hit).trans_lt big
  have ne : q.stage ≠ k := ((le_max_left ..).trans_lt lt).ne
  have below : q.money.gross .left < height k := by
    have early : bound x.1 < k := (le_max_right ..).trans_lt lt
    have value : q.money.gross .left ^ 2 < height k ^ 2 :=
      (large x.1).trans ((Nat.cast_lt.mpr early).trans_le (height_size k))
    exact lt_of_not_ge fun ge => value.not_ge
      (pow_le_pow_left₀ (zero_le_one.trans (height_pos _)) ge _)
  change want k (height k) q x.2 (q.tape Q x.2)
  rw [want, ite_eq_right ne, ite_eq_left below]
  exact fun eq => by rw [eq]; exact ref x.1

theorem paths (many : Long h) :
    ∃ (P : ℕ → Prices) (Q : Prices), UnitPrices Q ∧ (∀ k, UnitPrices (P k)) ∧
      (∀ k r, Plan k (height k) (play many (P k) r) (P k)) ∧
      ∀ n, ∃ N, ∀ k > N, P k n = Q n := by
  obtain ⟨Q, prices, ref⟩ := reference many
  choose P legal good agree using fun k => near many prices k (height k)
  refine ⟨P, Q, prices, legal, good, fun n => ?_⟩
  obtain ⟨N, ok⟩ := ref.eventual n
  exact ⟨N, fun k big => agree k n (ok k big)⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling
