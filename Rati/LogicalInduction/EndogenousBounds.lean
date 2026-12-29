/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EndogenousPolicy

/-!
# Finite certificates for prices of self-quoting bits

The margin-zero account starts at index zero. Its one-unit loss bound for
next-day releases gives a strict cumulative error bound of 24 through any
checked prefix. With arbitrary delays the two-unit reserve gives 48 on dates
the account can trade. The finite certificates use the actual firm checks.
-/

namespace Rati.LogicalInduction.Endogenous

open Adaptive OpenFrontier

namespace Diagonal

open Bits Delay

variable (D : Diagonal) (P : Prices) {τ r : ℚ}

open Existence

variable {P : Prices} {enum : ℕ → Policy ℕ} {N : ℕ}
  {fp : FiniteProjectionStream (D.bits.stream P) bitPayoff}

/-- The survivor earns this much from a full signed-discrepancy order. -/
def loss (P : Prices) (i : ℕ) : ℚ :=
  (P i i - D.level P i)^2 + D.buffer P i * |P i i - D.level P i|

private theorem estimate (ok : CheckedThrough fp enum P N)
    (first : enum 0 = D.policy 0) (b : ℕ)
    (reserve : ∀ m ≤ N, D.clock.openVolume (D.request P 0) (m + 1) m ≤ b) :
    (∑ i ∈ Finset.range (N+1),
      D.bits.gain P (D.clock.fill (D.request P 0)) i) < 3 * 2^(0+b+2) := by
  have nn (i : ℕ) : 0 ≤ D.bits.gain P (D.request P 0) i := by
    simpa only [zero_mul] using D.margin_gain P le_rfl i
  have trades : shiftTrader 0 ((enum 0).toTrader P) = D.clock.trader (D.request P 0) := by
    rw [first, D.policy_eq]
    funext i
    simp [shiftTrader]
  have bound := ok.profit 0 b (fun m hm w hw => by
    rw [trades]
    exact (neg_le_neg (reserve m hm)).trans (D.bits.risk P (D.request P 0) m
      (fun i hi => ok.prices i (hi.trans hm) i) nn w hw)) _ (D.bits.survives P N)
  rw [trades] at bound
  simpa only [worldProfit, dayProfit, trader, portfolioProfit_single, gain] using bound

/-- No assumption on future quotes. One account, at index zero, suffices. -/
theorem checked_tomorrow (next : D.clock = tomorrow) (ok : CheckedThrough fp enum P N)
    (first : enum 0 = D.policy 0) :
    (∑ i ∈ Finset.range (N+1), D.loss P i) < 24 := by
  have reserve (m : ℕ) (hm : m ≤ N) : D.clock.openVolume (D.request P 0) (m + 1) m ≤ 1 := by
    rw [next, account, Finset.sum_range_succ, immediate]
    have old (i : ℕ) (hi : i ∈ Finset.range m) :
        (if m < tomorrow.due i then |D.request P 0 i| else 0) = 0 :=
      ite_eq_right (not_lt_of_ge (show tomorrow.due i ≤ m from Finset.mem_range.mp hi))
    rw [Finset.sum_eq_zero old, zero_add, ite_eq_left (tomorrow.later _)]
    exact D.request_bound P m (ok.prices m hm m) le_rfl
  have bound := D.estimate ok first 1 reserve
  rw [next, immediate] at bound
  simpa only [D.zero_gain, loss, show (3:ℚ) * 2^(0+1+2:ℕ) = 24 by norm_num] using bound

/-- For arbitrary delays this certificate charges the dates on which the
account was open to trade. -/
theorem checked_delayed (ok : CheckedThrough fp enum P N)
    (first : enum 0 = D.policy 0) :
    (∑ i ∈ Finset.range (N+1),
      if D.clock.openVolume (D.request P 0) i i < 1 then D.loss P i else 0) < 48 := by
  have reserve (m : ℕ) (hm : m ≤ N) : D.clock.openVolume (D.request P 0) (m + 1) m ≤ 2 :=
    D.clock.reserve _ m (fun i hi => D.request_bound P i (ok.prices i (hi.trans hm) i) le_rfl)
  have bound := D.estimate ok first 2 (by simpa using reserve)
  have eq (i : ℕ) : D.bits.gain P (D.clock.fill (D.request P 0)) i =
      if D.clock.openVolume (D.request P 0) i i < 1 then D.loss P i else 0 := by
    by_cases hi : D.clock.openVolume (D.request P 0) i i < 1
    · rw [ite_eq_left hi, loss, ← D.zero_gain]
      simp only [gain, fill, ite_eq_left hi]
    · simp [gain, fill, hi]
  simpa only [eq, show (3:ℚ) * 2^(0+2+2:ℕ) = 48 by norm_num] using bound

end Diagonal

end Rati.LogicalInduction.Endogenous
