/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveTests

/-!
# A finite bound for an adaptive account, including delayed tests

Only the market-maker checks through the horizon are needed. The bound is
explicit in the account index and its guaranteed downside since activation.
It is specific to the firm's geometric capital allocation. Logical induction
alone gives no such uniform finite-horizon bound.
-/

namespace Rati.LogicalInduction.Adaptive

open Construction Existence

variable {Φ World : Type*} [DecidableEq Φ]
  {W : WorldStream World} {eval : World → Φ → ℚ}

/-- Every tested vector uses the actual published past. Histories may be
padded arbitrarily elsewhere. No future price check is required. -/
structure CheckedThrough (fp : FiniteProjectionStream W eval)
    (enum : ℕ → Policy Φ) (P : Market Φ ℚ) (N : ℕ) : Prop where
  bounded : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1
  prices : ∀ n ≤ N, ∀ φ, 0 ≤ P n φ ∧ P n φ ≤ 1
  checked : ∀ n ≤ N, ∃ h : Market Φ ℚ, (∀ d < n, h d = P d) ∧
    Proposer.passes fp (freeze enum h) h n (P n) = true

theorem market_checked [Encodable Φ] (fp : FiniteProjectionStream W eval)
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (enum : ℕ → Policy Φ) (propose : ℕ → Market Φ ℚ → Φ → ℚ) (N : ℕ) :
    CheckedThrough fp enum (market fp h01 enum propose) N :=
  ⟨h01, fun d _ => market_unit fp h01 enum propose d, fun n _ =>
    ⟨(history fp h01 enum propose n).val, history_past fp h01 enum propose n,
      market_passes fp h01 enum propose n⟩⟩

variable {fp : FiniteProjectionStream W eval} {enum : ℕ → Policy Φ}
  {P : Market Φ ℚ} {N : ℕ}

/-- For policy k, use the budget copy with b+1 units of capital. Its orders
are unmodified when downside is at most b in every plausible world. -/
private theorem CheckedThrough.profit_of_unit (ok : CheckedThrough fp enum P N)
    (unit : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) (k b : ℕ)
    (risk : ∀ m ≤ N, ∀ w ∈ W.atDay m,
      -(b : ℚ) ≤ worldProfit P eval (shiftTrader k ((enum k).toTrader P)) w m)
    (w : World) (hw : w ∈ W.atDay N) :
    worldProfit P eval (shiftTrader k ((enum k).toTrader P)) w N < 3 * 2^(k+b+2) := by
  let e := freeze enum P
  let T := fun j => (e j).toTrader P
  let B := fun j a => budgeterTrader fp (e j) j ((a+1 : ℕ) : ℚ) P
  let C := EfficiencyClass.l1Cutoff e
  have hB : ∀ j a, IsBudgeted W eval P ((a+1 : ℕ) : ℚ) (shiftTrader j (T j)) (B j a) :=
    fun j a => budgeter_isBudgeted fp (e j) j (by positivity) P
  have hzero : ∀ j a n, n < j → B j a n = 0 :=
    fun j a n hn => budgeterTrader_zero_of_lt fp (e j) j _ P hn
  obtain ⟨cut, tail⟩ := EfficiencyClass.l1Cutoff_spec e unit ok.bounded B hB
  have lower := tradingFirm_profit_bound T B C hB hzero cut tail k b N w hw
  have upper : worldProfit P eval (tradingFirmTrader (fun j => shiftTrader j (T j)) B C) w N
      < 1 := by
    refine marketMaker_prefix_lt_one N ?_ hw
    intro n hn v hv
    obtain ⟨h, past, passed⟩ := ok.checked n hn
    rw [(freeze_replay enum past).check fp h (P n)] at passed
    unfold dayProfit
    rw [tradingFirmTrader_eq_tradingFirmDay fp e P h n past]
    exact (Proposer.passes_iff ..).mp passed v hv
  have same : worldProfit P eval (B k b) w N =
      worldProfit P eval (shiftTrader k ((enum k).toTrader P)) w N := by
    unfold worldProfit
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnN := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    unfold dayProfit
    rw [(hB k b).eq_of_gt n]
    · rfl
    · intro m hm v hv
      exact lt_of_lt_of_le (by push_cast; linarith) (risk m (hm.trans hnN) v hv)
  have h := lower.trans_lt upper
  rw [same, ← pow_add, show k+1+(b+1) = k+b+2 by omega, one_div_pow, one_div_mul_eq_div] at h
  apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 2^(k+b+2))).mp
  linarith

/-- Profit is independent of the future, even when the unobserved portion of
the market would fail the unit interval requirement. Pad that portion by zero. -/
theorem CheckedThrough.profit (ok : CheckedThrough fp enum P N) (k b : ℕ)
    (risk : ∀ m ≤ N, ∀ w ∈ W.atDay m,
      -(b : ℚ) ≤ worldProfit P eval (shiftTrader k ((enum k).toTrader P)) w m)
    (w : World) (hw : w ∈ W.atDay N) :
    worldProfit P eval (shiftTrader k ((enum k).toTrader P)) w N < 3 * 2^(k+b+2) := by
  let Q : Market Φ ℚ := fun d => if d ≤ N then P d else fun _ => 0
  have through (d : ℕ) (hd : d ≤ N) : Q d = P d := ite_eq_left hd
  have unit : ∀ d φ, 0 ≤ Q d φ ∧ Q d φ ≤ 1 := by
    intro d φ
    by_cases hd : d ≤ N
    · rw [through d hd]
      exact ok.prices d hd φ
    · simp [Q, hd]
  have padded : CheckedThrough fp enum Q N := by
    refine ⟨ok.bounded, fun d _ => unit d, fun d hd => ?_⟩
    obtain ⟨h, past, passes⟩ := ok.checked d hd
    rw [through d hd]
    exact ⟨h, fun t ht => (past t ht).trans (through t (ht.le.trans hd)).symm, passes⟩
  have eq (m : ℕ) (hm : m ≤ N) (v : World) :
      worldProfit Q eval (shiftTrader k ((enum k).toTrader Q)) v m =
      worldProfit P eval (shiftTrader k ((enum k).toTrader P)) v m := by
    unfold worldProfit dayProfit portfolioProfit shiftTrader
    refine Finset.sum_congr rfl fun n hn => ?_
    have h := (Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans hm
    rw [(enum k).isCausal Q P n (fun d hd => through d (hd.trans h)), through n h]
  rw [← eq N le_rfl w]
  apply padded.profit_of_unit unit k b _ w hw
  intro m hm v hv
  rw [eq m hm v]
  exact risk m hm v hv

end Rati.LogicalInduction.Adaptive

namespace Rati.LogicalInduction.AdaptiveTests

open Adaptive MovingClaims Existence

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {N : ℕ}

/-- Only the trades from the account's activation date are counted. -/
def activeLoss (start : ℕ) (tests : ℕ → Test Φ) (P : Market Φ ℚ) (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (N+1), if start ≤ n then (tests n).loss (P n) else 0

private theorem nonneg (start : ℕ) (tests : ℕ → Test Φ) (P : Market Φ ℚ) (N : ℕ) :
    0 ≤ activeLoss start tests P N := by
  apply Finset.sum_nonneg
  intro n _
  split
  · exact mul_nonneg (tests n).nonneg (sq_nonneg _)
  · exact le_rfl

private theorem loss_vs_profit (tests : ℕ → Test Φ) (start : ℕ)
    (reveal : ℕ → ℕ) (risk : ℕ → ℚ) (hr : ∀ n ≤ N, 0 ≤ risk n)
    (early : ∀ n ≤ N, ∀ w ∈ W.atDay n, (tests n).quote (eval w) ≤ (tests n).upper + risk n)
    (valid : ∀ n, reveal n ≤ N → ∀ w ∈ W.atDay (reveal n),
      (tests n).quote (eval w) ≤ (tests n).upper)
    (w : World) (hw : w ∈ W.atDay N) :
    activeLoss start tests P N ≤
      worldProfit P eval (shiftTrader start ((Test.strategy tests).toTrader P)) w N +
        Test.exposure tests P reveal risk N := by
  unfold activeLoss worldProfit Test.exposure
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  by_cases active : start ≤ n
  · simp only [dayProfit, shiftTrader, active, ↓reduceIte]
    apply Test.loss_le_profit_add tests P eval n w
    split
    · rename_i ready
      rw [add_zero]
      exact valid n ready w (W.anti ready hw)
    · exact early n h w (W.anti h hw)
  · simp only [dayProfit, shiftTrader, active, ↓reduceIte, portfolioProfit_zero, zero_add]
    exact mul_nonneg (mul_nonneg (tests n).nonneg (le_max_left ..))
      (by split <;> first | exact le_rfl | exact hr n h)

variable [DecidableEq Φ] {fp : FiniteProjectionStream W eval}
  (base : ℕ → Policy Φ) (audits : ℕ → Audit Φ)

/-- The k-th adaptive audit has index 2k. With nonnegative risk allowances,
even exposure computed over the entire record may be used as an upper bound.
Only reports released through N must already validate their tests. -/
theorem checked_delayed (ok : CheckedThrough fp (bank base audits) P N)
    (live : (W.atDay N).Nonempty) (k b : ℕ)
    (reveal : ℕ → ℕ) (risk : ℕ → ℚ) (hr : ∀ n ≤ N, 0 ≤ risk n)
    (early : ∀ n ≤ N, ∀ w ∈ W.atDay n, (selected (audits k) P n).quote (eval w) ≤
      (selected (audits k) P n).upper + risk n)
    (valid : ∀ n, reveal n ≤ N → ∀ w ∈ W.atDay (reveal n),
      (selected (audits k) P n).quote (eval w) ≤ (selected (audits k) P n).upper)
    (budget : ∀ m ≤ N, Test.exposure (selected (audits k) P) P reveal risk m ≤ b) :
    activeLoss (2*k) (selected (audits k) P) P N < 3 * 2^(2*k+b+2) + b := by
  let tests := selected (audits k) P
  have gain : ∀ m ≤ N, ∀ w ∈ W.atDay m,
      activeLoss (2*k) tests P m ≤
        worldProfit P eval (shiftTrader (2*k) ((bank base audits (2*k)).toTrader P)) w m + b := by
    intro m hm w hw
    rw [bank_even]
    exact (loss_vs_profit (P := P) tests (2*k) reveal risk
      (fun n h => hr n (h.trans hm)) (fun n h => early n (h.trans hm))
      (fun n h => valid n (h.trans hm)) w hw).trans (add_le_add_right (budget m hm) _)
  have down : ∀ m ≤ N, ∀ w ∈ W.atDay m, -(b : ℚ) ≤
      worldProfit P eval (shiftTrader (2*k) ((bank base audits (2*k)).toTrader P)) w m := by
    intro m hm w hw
    linarith [gain m hm w hw, nonneg (2*k) tests P m]
  obtain ⟨w, hw⟩ := live
  exact (gain N le_rfl w hw).trans_lt (add_lt_add_left (ok.profit (2*k) b down w hw) _)

/-- An immediately sound registered critic has an explicit loss allowance,
uniform in the time horizon and in the model supplying proposals. -/
theorem checked_loss (ok : CheckedThrough fp (bank base audits) P N)
    (live : (W.atDay N).Nonempty) (k : ℕ)
    (valid : ∀ n ≤ N, ∀ w ∈ W.atDay n, (selected (audits k) P n).quote (eval w) ≤
      (selected (audits k) P n).upper) :
    activeLoss (2*k) (selected (audits k) P) P N < 12 * 4^k := by
  have h := checked_delayed base audits ok live k 0 id (fun _ => 0) (by simp)
    (by simpa using valid) valid (by simp [Test.exposure])
  convert h using 1
  rw [add_zero, pow_add, pow_mul]
  norm_num
  ring

end Rati.LogicalInduction.AdaptiveTests
