/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelayDeadline

/-!
# Two separate single-bit readers against every market

The reference reader trades only the reference and the last permitted
copy. The copy reader trades only the reference and today's copy. Their
policies are fixed before the market is chosen and the same two accounts
work for all unit-price paths.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

/-- Each policy sees the bit selected for its own side. Its only possible
orders are on the reference and a single prescribed destination. -/
structure Pair (h : ℕ → ℕ) where
  policies : Bool → Bool → Policy Claim
  narrow : ∀ s z n hist j, some j ∈ ((policies s z).day n hist).tradedClaims →
    j = dest h n s

variable {h a b : ℕ → ℕ} {P Q : Prices} {r k i n : ℕ}

namespace Pair

noncomputable def run (d : Pair h) (a b : ℕ → ℕ) (P : Prices) (s : Bool) : Trader Claim ℚ :=
  fun n => (d.policies s (observe a b P n s)).toTrader P n

def Wins (d : Pair h) (a b : ℕ → ℕ) : Prop :=
  ∀ P, UnitPrices P →
    (∀ s n w, w ∈ stream.atDay n → -2 ≤ worldProfit P payout (d.run a b P s) w n) ∧
    ∃ s, ExploitsStream stream payout P (d.run a b P s)

/-- A common bound on the date of a peak, valid independently of the
realized market. The winning side and world may depend on the target. -/
def Uniform (d : Pair h) (a b : ℕ → ℕ) : Prop :=
  ∀ M : ℚ, ∃ N : ℕ, ∀ P, UnitPrices P → ∃ n < N, ∃ s, ∃ w ∈ stream.atDay n,
    M < worldProfit P payout (d.run a b P s) w n

end Pair

namespace Plan

variable (p : Game h a b)

noncomputable def pair : Pair h :=
  ⟨p.policy, fun s z n hist j => p.policy_claim n hist s z j⟩

theorem uniform : p.pair.Uniform a b := by
  intro M
  let B := M + 2
  obtain ⟨K, big⟩ := exists_nat_gt (2 * B ^ 2)
  refine ⟨p.start (count B K + 1), fun P prices => ?_⟩
  obtain ⟨r, small, s, w, live, peak⟩ := p.deadline prices big
  have late := p.earlier (p.last_lt P r)
  refine ⟨p.finalDay P r, late.trans_le (p.inc.monotone (Nat.succ_le_succ small)), s, w, live, ?_⟩
  change M < worldProfit P payout (p.run P s) w (p.finalDay P r)
  unfold B at peak
  linarith only [peak]

theorem wins : p.pair.Wins a b := by
  intro P prices
  refine ⟨fun s _ _ live => p.risk prices s live, ?_⟩
  suffices high : ∃ s, UnboundedAboveStream stream payout P (p.pair.run a b P s) by
    obtain ⟨s, more⟩ := high
    exact ⟨s, ⟨2, fun _ _ live => p.risk prices s live⟩, more⟩
  by_contra! both
  unfold UnboundedAboveStream at both
  push Not at both
  obtain ⟨l, left⟩ := both false
  obtain ⟨r, right⟩ := both true
  obtain ⟨N, when⟩ := p.uniform (max l r)
  obtain ⟨n, _, s, w, live, peak⟩ := when P prices
  cases s
  · exact peak.not_ge ((left _ _ live).trans (le_max_left ..))
  exact peak.not_ge ((right _ _ live).trans (le_max_right ..))

end Plan

/-- Unbounded overlap at each fixed precision suffices. -/
theorem Deep.attack (many : Deep h a b) : ∃ d : Pair h, d.Wins a b ∧ d.Uniform a b := by
  obtain ⟨p⟩ := many.plan mesh
  exact ⟨p.pair, p.wins, p.uniform⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Relay
