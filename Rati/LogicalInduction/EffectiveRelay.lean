/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerReader
import Rati.LogicalInduction.EffectiveSpreadDigit

/-!
# A single round of trading with a later copy

One reader chooses a hedge on the later copy according to a bit of
the reference price. The other uses one bit of the current copy's
price. If the hedge is inactive or only partly active the second
reader can infer the first answer from the discount on the later
copy. No exchange of private information is allowed.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

def stake (k : ℕ) : ℚ := k + 1
def lot (k : ℕ) : ℚ := 1 / (512 * stake k)
def length (k : ℕ) : ℕ := 512 * (k + 1) ^ 2

theorem one_le_stake (k : ℕ) : 1 ≤ stake k := by simp [stake]
theorem stake_pos (k : ℕ) : 0 < stake k := zero_lt_one.trans_le (one_le_stake k)
theorem lot_pos (k : ℕ) : 0 < lot k := by
  have := stake_pos k
  unfold lot
  positivity

/-- A partial order on the current copy forces a full order on the other
copy. The other side can make many small sales before its first purchase. -/
structure Step (k : ℕ) (t e d x y : ℚ) : Prop where
  left : -lot k ≤ x ∧ x ≤ 1
  right : -stake k ≤ y ∧ y ≤ 1
  costLeft : -t / 8 ≤ x * e
  costRight : -(2 * stake k * t) ≤ y * d
  buyRight : y = 1 → t ≤ y * d
  buyLeft : x = 1 → 8 * stake k * t ≤ x * e
  fork : y = -stake k ∨ y = 1 ∨ x = 1 ∨ x = -lot k
  low : d ≤ t → y = -stake k
  high : 2 * t ≤ d → y = 1

/-- Price differences from the reference leg. -/
def gap (P : Prices) (n j : ℕ) : ℚ := P n none - P n (some j)

/-- Two finite binary menus at date n, with future leg j. The level
of the two digit questions can be chosen independently. -/
structure Choice (n j k : ℕ) (t : ℚ) (a b : ℕ) where
  left : Bool → ExpressibleFeature Claim ℚ
  right : Bool → ExpressibleFeature Claim ℚ
  rankLeft : ∀ z, (left z).rank ≤ n
  rankRight : ∀ z, (right z).rank ≤ n
  valid : ∀ P : Prices, UnitPrices P →
    Step k t (gap P n j) (gap P n n)
      ((left (digit a (P n none))).eval P) ((right (digit b (P n (some n)))).eval P)

end Rati.LogicalInduction.Universal.Effective.Corner.Relay
