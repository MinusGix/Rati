/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelayRisk

/-!
# A finite deadline for the pair of readers

Suppose neither account ever shows capital above B during the first
N blocks. Both scales are then at most B. Their product stays above a
half, so a full sale at stage K with K > 2B² is impossible. Below that
ceiling the product rises by a common positive amount on restarts.
Credit each stage change with enough to compensate any drop of product.
The resulting potential cannot stay bounded for all N.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

/-- A positive lower bound for all restart increments through K. -/
def rate : ℕ → ℚ
  | 0 => min 1 (level 0 0 / 16)
  | k+1 => min (rate k) (level (k+1) 0 / 16)

theorem rate_pos (K : ℕ) : 0 < rate K := by
  induction K with
  | zero => exact lt_min zero_lt_one (div_pos (level_pos ..) (by norm_num))
  | succ k ih => exact lt_min ih (div_pos (level_pos ..) (by norm_num))

theorem rate_le (K : ℕ) : rate K ≤ 1 := by
  induction K with
  | zero => exact min_le_left _ _
  | succ k ih => exact (min_le_left ..).trans ih

theorem rate_bound {k K : ℕ} (le : k ≤ K) : rate K ≤ level k 0 / 16 := by
  induction K with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero le; exact min_le_right _ _
  | succ K ih =>
    rcases le.eq_or_lt with rfl | lt
    · exact min_le_right _ _
    exact (min_le_left ..).trans (ih (Nat.le_of_lt_succ lt))

def potential (B : ℚ) (a : Account) : ℚ :=
  a.product + (B ^ 2 + 1) * a.stage

def bound (B : ℚ) (K : ℕ) := B ^ 2 + (B ^ 2 + 1) * K

/-- The required number of blocks depends only on the target. -/
def count (B : ℚ) (K : ℕ) := ⌊bound B K / rate K⌋₊ + 1

theorem count_large (B : ℚ) (K : ℕ) : bound B K < count B K * rate K := by
  apply (div_lt_iff₀ (rate_pos K)).mp
  rw [count, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

namespace Account

variable {B : ℚ} {K : ℕ} {a : Account} {u : Tape}

theorem Good.cap (good : a.Good) (low : ∀ s, a.scale s ≤ B) : a.product ≤ B ^ 2 := by
  rw [product, pow_two]
  exact mul_le_mul (low false) (low true) (good.1 _).le ((good.1 false).le.trans (low false))

theorem Good.room (good : a.Good) (low : ∀ s, a.scale s ≤ B)
    (peak : ∃ s, a.scale s * stake a.stage ≤ B) (large : 2 * B ^ 2 < K) : a.stage < K := by
  obtain ⟨s, mark⟩ := peak
  have eq : a.product = a.scale s * a.scale (!s) := by
    cases s <;> simp [product, mul_comm]
  have small : a.product * stake a.stage ≤ B ^ 2 := by
    rw [eq, mul_right_comm, pow_two]
    exact mul_le_mul mark (low _) (good.1 _).le ((good.1 false).le.trans (low false))
  have half := mul_le_mul_of_nonneg_right good.low (stake_pos a.stage).le
  unfold stake at small half
  exact Nat.cast_lt (α := ℚ) |>.mp (by linarith only [small, half, large])

theorem Good.rise (good : a.Good) (ok : u.Valid a.stage)
    (low : ∀ s, a.scale s ≤ B) (le : a.stage ≤ K) :
    potential B a + rate K ≤ potential B (a.close u) := by
  by_cases up : u.Advance a.stage
  · have next : (a.close u).stage = a.stage + 1 := by simp [Account.close, up]
    rw [potential, potential, next, Nat.cast_succ]
    linarith only [good.cap low, (good.close ok).low, rate_le K]
  have same : (a.close u).stage = a.stage := by simp [Account.close, up]
  rw [potential, potential, same]
  linarith only [good.restart ok up, rate_bound le]

end Account

namespace Plan

variable {h a b : ℕ → ℕ} {P Q : Prices} {r k i n : ℕ}
variable (p : Game h a b)

variable {B : ℚ} {N K : ℕ}

def Quiet (P : Prices) (B : ℚ) (N : ℕ) : Prop :=
  ∀ r ≤ N, ∀ s, ∀ w ∈ stream.atDay (p.finalDay P r),
    worldProfit P payout (p.run P s) w (p.finalDay P r) + 2 ≤ B

theorem progress (prices : UnitPrices P) (quiet : p.Quiet P B N) (large : 2 * B ^ 2 < K)
    (le : r ≤ N) :
    (p.account P r).stage ≤ K ∧ (r : ℚ) * rate K ≤ potential B (p.account P r) := by
  induction r with
  | zero =>
    refine ⟨Nat.zero_le _, ?_⟩
    norm_num [account, Account.initial, potential, Account.product]
  | succ r ih =>
    have lt := Nat.le_of_succ_le le
    obtain ⟨early, gain⟩ := ih lt
    have low (s) := (p.funds prices r s).trans (quiet r lt s none (none_live _))
    refine ⟨?_, ?_⟩
    · by_cases up : (p.record P r).Advance (p.account P r).stage
      · obtain ⟨s, high⟩ := p.peak prices up
        have room := (p.good prices r).room low
          ⟨s, high.trans (quiet r lt s _ (downturn_live _))⟩ large
        rw [account]
        exact (Account.stages ..).trans room
      rw [account]
      change ((p.account P r).close (p.record P r)).stage ≤ K
      simpa only [Account.close, ite_eq_right up] using early
    rw [account, Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add_left gain _).trans
      ((p.good prices r).rise (p.valid_record prices r) low early)

theorem deadline (prices : UnitPrices P) (large : 2 * B ^ 2 < K) :
    ∃ r ≤ count B K, ∃ s, ∃ w ∈ stream.atDay (p.finalDay P r),
      B < worldProfit P payout (p.run P s) w (p.finalDay P r) + 2 := by
  by_contra! bad
  obtain ⟨le, gain⟩ := p.progress prices (B := B) (N := count B K) bad large le_rfl
  have low (s) := (p.funds prices (count B K) s).trans (bad _ le_rfl s none (none_live _))
  have cap := (p.good prices _).cap low
  exact (count_large B K).not_ge (gain.trans (add_le_add cap
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity))))

end Plan
end Rati.LogicalInduction.Universal.Effective.Corner.Relay
