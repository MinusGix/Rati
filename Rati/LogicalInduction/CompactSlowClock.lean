/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBarrier

/-!
# A slowly resolving stream of evidence

Blocks quadruple in length each time the remaining uncertainty
halves. The clock is independent of prices and orders.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Slow

open BooleanFrontier
open Universal

variable {n b t : ℕ} {p : Unit → ℚ} {a : Gamble Unit ℚ}

def base (b : ℕ) := 16 * 2^b
def span (b : ℕ) := base b ^ 2
def scale (b : ℕ) : ℚ := base b
def radius (b : ℕ) : ℚ := (1/2)^b

theorem base_min (b) : 16 ≤ base b := by
  unfold base
  have : 0 < 2^b := by positivity
  omega

theorem long (b) : 256 ≤ span b := by
  simpa [span] using Nat.pow_le_pow_left (base_min b) 2

theorem scale_min (b) : 16 ≤ scale b := by
  unfold scale
  exact_mod_cast base_min b

theorem scale_pos (b) : 0 < scale b := lt_of_lt_of_le (by norm_num) (scale_min b)
theorem radius_pos (b) : 0 < radius b := by unfold radius; positivity

theorem scale_succ (b) : scale (b + 1) = scale b * 2 := by
  simp [scale, base, pow_succ, mul_assoc]

theorem cast_span (b) : (span b : ℚ) = scale b ^ 2 := by
  simp [span, scale]

def start (b : ℕ) := ∑ i ∈ range b, span i

@[simp] theorem start_zero : start 0 = 0 := by simp [start]

theorem start_succ (b) : start (b + 1) = start b + span b :=
  sum_range_succ span b

theorem increasing : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [start_succ]
  have := long i
  omega

theorem after (n : ℕ) : ∃ b, n < start (b + 1) := ⟨n, increasing.id_le (n+1)⟩

def block (n : ℕ) := Nat.find (after n)
def tick (n : ℕ) := n - start (block n)

theorem before (n) : n < start (block n+1) := Nat.find_spec (after n)

theorem begun (n) : start (block n) ≤ n := by
  by_cases zero : block n = 0
  · simp [zero]
  have lt : block n - 1 < Nat.find (after n) := by change _ < block n; omega
  have := Nat.find_min (after n) lt
  rw [Nat.sub_add_cancel (by omega)] at this
  exact le_of_not_gt this

theorem locate (h : start b ≤ n) (l : n < start (b + 1)) : block n = b := by
  have bound := Nat.find_min' (after n) l
  have left := increasing.lt_iff_lt.mp (h.trans_lt (before n))
  exact le_antisymm bound (by omega)

theorem at_tick (h : t < span b) :
    block (start b + t) = b ∧ tick (start b + t) = t := by
  have eq := locate (n := start b + t) (b := b) (by omega) (by rw [start_succ]; omega)
  exact ⟨eq, by simp [tick, eq]⟩

@[simp] theorem at_start (b) : block (start b) = b := by
  simpa using (at_tick (show 0 < span b from lt_of_lt_of_le (by decide) (long b))).1

@[simp] theorem tick_start (b) : tick (start b) = 0 := by
  simp [tick]

theorem blocks : Monotone block := by
  intro i j hij
  exact Nat.find_min' (after i) (hij.trans_lt (before j))

theorem tick_lt (n) : tick n < span (block n) := by
  rw [tick, Nat.sub_lt_iff_lt_add (begun _), add_comm, ← start_succ]
  exact before n

theorem tomorrow (n) :
    (block (n+1) = block n ∧ tick (n+1) = tick n + 1) ∨
    (block (n+1) = block n + 1 ∧ tick (n+1) = 0) := by
  have h : n+1 = start (block n) + (tick n + 1) := by
    have := begun n
    unfold tick
    omega
  by_cases small : tick n + 1 < span (block n)
  · left
    rw [h]
    exact at_tick small
  have eq : n + 1 = start (block n + 1) := by
    rw [start_succ]
    have := tick_lt n
    omega
  right
  rw [eq, at_start, tick_start]
  exact ⟨rfl, rfl⟩

end Slow

end Rati.LogicalInduction.Compact
