/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.SearchDeadline

/-!
# When a bound on the number of mistakes gives way to a daily rate

The firm checks aggregate profit. If every active policy has nonnegative
profit each day in every plausible world, no budget copy is damped and
no policy can pay for another policy's gains. In this case the geometric
weights imply a daily rate for each critic. Even a single losing account
can invalidate that inference, as shown in `LateReversal.lean`.
-/

namespace Rati.LogicalInduction.Adaptive

open Construction Existence Rati.Math

variable {Φ World : Type*} [DecidableEq Φ]
  {W : WorldStream World} {eval : World → Φ → ℚ}

/-- When even the smallest account stays strictly inside its budget, all
budget copies trade identically. This identity works in either direction. -/
theorem passes_iff_full (fp : FiniteProjectionStream W eval) (enum : ℕ → Policy Φ)
    (P h : Market Φ ℚ) (n : ℕ) (past : ∀ d < n, h d = P d)
    (safe : ∀ k ≤ n, ∀ m ≤ n, ∀ w ∈ W.atDay m,
      -1 < worldProfit P eval (shiftTrader k ((enum k).toTrader P)) w m) :
    Proposer.passes fp (freeze enum h) h n (P n) = true ↔
      ∀ w ∈ W.atDay n, (∑ k ∈ Finset.range (n+1), (1/2 : ℚ)^(k+1) *
        dayProfit P eval ((enum k).toTrader P) w n) ≤ (1/2 : ℚ)^(n+1) := by
  rw [(freeze_replay enum past).check fp h (P n), Proposer.passes_iff,
    ← tradingFirmTrader_eq_tradingFirmDay fp (freeze enum P) P h n past]
  have eq (k b : ℕ) (hk : k ≤ n) :
      budgeterTrader fp (freeze enum P k) k ((b+1 : ℕ) : ℚ) P n = (enum k).toTrader P n := by
    have bud := budgeter_isBudgeted fp (freeze enum P k) k
      (by positivity : (0 : ℚ) < ((b+1 : ℕ) : ℚ)) P
    rw [bud.eq_of_gt n]
    · rw [shiftTrader, ite_eq_left hk]
      rfl
    · intro m hm w hw
      exact lt_of_le_of_lt (by push_cast; linarith [Nat.cast_nonneg (α := ℚ) b])
        (safe k hk m hm w hw)
  have sum (w : World) (s : Finset ℕ) (f : ℕ → Portfolio Φ ℚ) :
      portfolioProfit (fun _ => P n) eval (∑ k ∈ s, f k) w n =
        ∑ k ∈ s, portfolioProfit (fun _ => P n) eval (f k) w n := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, portfolioProfit_add, ih]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  apply iff_of_eq
  congr 1
  rw [tradingFirmTrader, sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [portfolioProfit_add, sum, portfolioProfit_smul, eq k _ le, shiftTrader,
    le, ↓reduceIte]
  let q := dayProfit P eval ((enum k).toTrader P) w n
  let C := EfficiencyClass.l1Cutoff (freeze enum P) n
  change (∑ b ∈ Finset.range (C+1), (1/2 : ℚ)^(k+1) * (1/2 : ℚ)^(b+1) * q) +
    (1/2 : ℚ)^(k+1) * (1/2 : ℚ)^(C+1) * q = (1/2 : ℚ)^(k+1) * q
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_half_pow_succ]
  ring

variable {fp : FiniteProjectionStream W eval} {enum : ℕ → Policy Φ}
  {P : Market Φ ℚ} {N : ℕ}

/-- If no active policy ever loses through N, the day-N profit of a single
policy is bounded by the daily allowance divided by its weight. -/
theorem CheckedThrough.daily (ok : CheckedThrough fp enum P N)
    (gains : ∀ m ≤ N, ∀ j ≤ m, ∀ w ∈ W.atDay m, 0 ≤ dayProfit P eval ((enum j).toTrader P) w m)
    (k : ℕ) (hk : k ≤ N) (w : World) (hw : w ∈ W.atDay N) :
    dayProfit P eval ((enum k).toTrader P) w N ≤ (1/2 : ℚ)^(N-k) := by
  obtain ⟨h, past, passed⟩ := ok.checked N le_rfl
  have safe : ∀ j ≤ N, ∀ m ≤ N, ∀ v ∈ W.atDay m,
      -1 < worldProfit P eval (shiftTrader j ((enum j).toTrader P)) v m := by
    intro j _ m hm v hv
    refine lt_of_lt_of_le (by norm_num : (-1 : ℚ) < 0) (Finset.sum_nonneg ?_)
    intro d hd
    have dm := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
    by_cases dj : j ≤ d
    · simpa only [dayProfit, shiftTrader, dj, ↓reduceIte] using
        gains d (dm.trans hm) j dj v (W.anti dm hv)
    · simp [dayProfit, shiftTrader, dj]
  have total := (passes_iff_full fp enum P h N past safe).mp passed w hw
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℚ) < (1/2 : ℚ)^(k+1))
  rw [← pow_add, show k+1+(N-k) = N+1 by omega]
  exact le_trans (Finset.single_le_sum (f := fun j => (1/2 : ℚ)^(j+1) *
    dayProfit P eval ((enum j).toTrader P) w N)
    (fun j hj => mul_nonneg (by positivity)
      (gains N le_rfl j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) w hw))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) total

end Rati.LogicalInduction.Adaptive

namespace Rati.LogicalInduction.AdaptiveTests

open Adaptive MovingClaims Existence

variable {Φ World : Type*} [DecidableEq Φ] {W : WorldStream World}
  {eval : World → Φ → ℚ} {P : Market Φ ℚ} {N : ℕ}
  {fp : FiniteProjectionStream W eval}
  (base : ℕ → Policy Φ) (audits : ℕ → Audit Φ)

omit [DecidableEq Φ] in
/-- The weighted squared excess of a valid audit is covered by its daily profit. -/
theorem loss_le_day (a : Audit Φ) (P : Market Φ ℚ) (eval : World → Φ → ℚ)
    (m : ℕ) (w : World)
    (valid : (selected a P m).quote (eval w) ≤ (selected a P m).upper) :
    (selected a P m).loss (P m) ≤ dayProfit P eval ((critic a).toTrader P) w m := by
  have gain := Test.loss_le_profit_add (selected a P) P eval m w (r := 0)
    (by rwa [add_zero])
  rw [mul_zero, add_zero] at gain
  exact gain

/-- The bound depends on time since activation. Only active audits need to be
valid, and base policies may be present if their daily gains are nonnegative. -/
theorem daily_loss (ok : CheckedThrough fp (bank base audits) P N)
    (live : (W.atDay N).Nonempty)
    (gains : ∀ m ≤ N, ∀ j, 2 * j + 1 ≤ m → ∀ w ∈ W.atDay m,
      0 ≤ dayProfit P eval ((base j).toTrader P) w m)
    (valid : ∀ m ≤ N, ∀ j, 2 * j ≤ m → ∀ w ∈ W.atDay m,
      (selected (audits j) P m).quote (eval w) ≤ (selected (audits j) P m).upper)
    (k : ℕ) (hk : 2 * k ≤ N) :
    (selected (audits k) P N).loss (P N) ≤ (1/2 : ℚ)^(N-2*k) := by
  obtain ⟨w, hw⟩ := live
  have all : ∀ m ≤ N, ∀ j ≤ m, ∀ v ∈ W.atDay m,
      0 ≤ dayProfit P eval ((bank base audits j).toTrader P) v m := by
    intro m hm j hj v hv
    unfold bank
    split
    · have paid := loss_le_day (audits (j/2)) P eval m v
        (valid m hm _ (by omega) v hv)
      exact le_trans (mul_nonneg (selected (audits (j/2)) P m).nonneg (sq_nonneg _)) paid
    · exact gains m hm _ (by omega) v hv
  have cap := ok.daily all (2*k) hk w hw
  rw [bank_even] at cap
  exact (loss_le_day _ P eval N w (valid N le_rfl k hk w hw)).trans cap

end Rati.LogicalInduction.AdaptiveTests

namespace Rati.LogicalInduction.SearchDeadline

open Adaptive AdaptiveTests

variable {I World : Type*} [DecidableEq I] {W : WorldStream World}
  {cost : World → I → Option ℕ} {P : Market (Claim I) ℚ} {N : ℕ}
  {fp : Existence.FiniteProjectionStream W (paid cost)}
  (base : ℕ → Policy (Claim I)) (choose : ℕ → Selector I)

/-- If the other policies never lose, the selected reversal itself has a
daily rate, including when the critic chooses new runs or deadlines. -/
theorem daily_reversal (ok : CheckedThrough fp (bank base (fun j => audit (choose j))) P N)
    (live : (W.atDay N).Nonempty)
    (gains : ∀ m ≤ N, ∀ j, 2 * j + 1 ≤ m → ∀ w ∈ W.atDay m,
      0 ≤ dayProfit P (paid cost) ((base j).toTrader P) w m)
    (k : ℕ) (hk : 2 * k ≤ N) :
    violation (choose k) P N ^ 2 ≤ (1/2 : ℚ)^(N-2*k) := by
  have h := daily_loss base (fun j => audit (choose j)) ok live gains
    (fun _ _ _ _ w _ => Comparison.valid _ cost w) k hk
  simpa only [violation, selected, audit, Comparison.squared] using h

end Rati.LogicalInduction.SearchDeadline
