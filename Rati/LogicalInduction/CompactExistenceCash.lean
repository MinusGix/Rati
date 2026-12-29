/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceGrid

/-!
# Preserving capital off the interpolation grid

Before today's order, all earlier fresh claims have settled true.
Limit the order by the wealth remaining in either settlement.
The extra half-unit in the denominator permits a safe inverse at
zero wealth. The pulse already has the required half-unit reserve,
so this operation leaves it unchanged.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

namespace Language

open Profile.Syntax
open Diagonal (orders)
variable {C : Programs I}
variable {H : Bits → I → ℕ → Feature}

namespace Shield

open Diagonal (mark discount)
variable {b p x : ℚ} {r : ℕ → Feature}

def debt (p x : ℚ) := max 1 (max (2 * (x * (p - 1))) (2 * (x * p)))

def factor (b p x : ℚ) := min 1 (2 * (1 + b) * (1 / debt p x))

def clip (b p x : ℚ) := x * factor b p x

theorem debt_pos (p x) : 0 < debt p x := zero_lt_one.trans_le (le_max_left ..)

theorem clip_bound (floor : -1 ≤ b) (z : ℚ) (risk : 2 * (x * z) ≤ debt p x) :
    clip b p x * z ≤ 1 + b := by
  have pos := debt_pos p x
  have cap : factor b p x ≤ 2 * (1 + b) / debt p x := by
    simp only [factor, div_eq_mul_inv, one_mul]
    exact min_le_right ..
  have nonneg : 0 ≤ factor b p x := le_min zero_le_one
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity))
  have low := mul_le_mul_of_nonneg_left risk nonneg
  have high := (le_div_iff₀ pos).mp cap
  unfold clip
  linarith only [low, high]

theorem limits (floor : -1 ≤ b) (p x) :
    -1 ≤ b + clip b p x * (1 - p) ∧ -1 ≤ b + clip b p x * (1 - p) - clip b p x := by
  have left := clip_bound (p := p) (x := x) floor (p-1)
    ((le_max_left ..).trans (le_max_right ..))
  have right := clip_bound (p := p) (x := x) floor p
    ((le_max_right ..).trans (le_max_right ..))
  constructor <;> linarith only [left, right]

theorem full (reserve : -1 ≤ 2 * b) (endpoints : -1 ≤ b + x * (1 - p) ∧
    -1 ≤ b + x * (1 - p) - x) : clip b p x = x := by
  have room : debt p x ≤ 2 * (1+b) := by
    simp only [debt, max_le_iff]
    constructor
    · linarith
    constructor <;> linarith [endpoints.1, endpoints.2]
  have eq : factor b p x = 1 := by
    apply min_eq_left
    rw [← mul_div_assoc, mul_one, one_le_div (debt_pos ..)]
    exact room
  rw [clip, eq, mul_one]

theorem pulse (u : Bits) (P : Path) (n : ℕ) :
    clip (Pulse.cash u P n) (P n n) (Pulse.quantity u P n) = Pulse.quantity u P n := by
  apply full (Pulse.reserve _ _ _)
  have low := Pulse.floor u P
  rw [Pulse.trade_eq] at low
  have next := (Diagonal.marks_iff P _ (fun x => -1 ≤ x)).mp low n
  simp only [Pulse.cash, mark, sum_range_succ, discount] at next ⊢
  exact next

end Shield

end Language

end Existence

end Rati.LogicalInduction.Compact
