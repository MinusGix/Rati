/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffOrders

/-!
# Implementing the block orders as causal policies

The selected day, current block, account scales and the decision to
continue all depend on the strict past. The single private answer
selects between two valid expressions on the date itself.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable (many : Long h)
variable (p : Person)

open Classical in
noncomputable def output (P : Prices) (n : ℕ) (z : Bool) : DayStrategy Claim ℚ :=
  if ex : ∃ v, Active many P n v then
    let v := Classical.choose ex
    (play many P v.1).post p v.2 z
  else ⟨[]⟩

theorem output_on {v : ℕ × ℕ} (onDay : Active many P n v) (z : Bool) :
    output many p P n z = (play many P v.1).post p v.2 z := by
  have ex : ∃ u, Active many P n u := ⟨v, onDay⟩
  rw [output, dite_eq_left ex, active_eq many (Classical.choose_spec ex) onDay]

theorem output_off (idle : ¬ ∃ u, Active many P n u) (z : Bool) :
    output many p P n z = ⟨[]⟩ := by rw [output, dite_eq_right idle]

theorem output_past (past : ∀ j < n, P j = Q j) (z : Bool) :
    output many p P n z = output many p Q n z := by
  by_cases ex : ∃ u, Active many P n u
  · obtain ⟨u, act⟩ := ex
    obtain ⟨eq, next⟩ := persists many act past
    rw [output_on _ _ act, output_on _ _ next, eq]
  have no : ¬ ∃ u, Active many Q n u := by
    rintro ⟨u, act⟩
    exact ex ⟨u, (persists many act (fun j lt => (past j lt).symm)).2⟩
  rw [output_off _ _ ex, output_off _ _ no]

theorem output_rank (P : Prices) (n : ℕ) (z : Bool) :
    (output many p P n z).rank ≤ n := by
  by_cases ex : ∃ u, Active many P n u
  · obtain ⟨u, act⟩ := ex
    rw [output_on _ _ act]
    exact ((play many P u.1).post_rank p _ _).trans_eq act.2
  rw [output_off _ _ ex]
  exact Nat.zero_le _

theorem output_listed (today : ∀ n, n ≤ h n) (z : Bool)
    (mem : some j ∈ (output many p P n z).tradedClaims) : j ≤ p.calendar h n := by
  by_cases ex : ∃ u, Active many P n u
  · obtain ⟨u, act⟩ := ex
    rw [output_on _ _ act] at mem
    let q := play many P u.1
    exact (q.post_listed today (act.1.trans_lt (q.inside P)) p z mem).trans_eq
      (congrArg (p.calendar h) act.2)
  simp only [output_off _ _ ex, DayStrategy.tradedClaims] at mem
  simp at mem

private def fill {n : ℕ} (hist : Fin n → Claim → ℚ) : Prices :=
  fun i => if lt : i < n then hist ⟨i, lt⟩ else 0

noncomputable def policy (z : Bool) : Policy Claim where
  day n hist := output many p (fill hist) n z
  causal n hist := output_rank many p (fill hist) n z

theorem listed (today : ∀ n, n ≤ h n) (z : Bool) (n : ℕ) (hist : Fin n → Claim → ℚ)
    (j : ℕ) (late : p.calendar h n < j) :
    some j ∉ ((policy many p z).day n hist).tradedClaims :=
  fun mem => late.not_ge (output_listed many p today z (P := fill hist) mem)

theorem policy_day (P : Prices) (n : ℕ) (z : Bool) :
    (policy many p z).day n (fun i => P i.val) = output many p P n z :=
  output_past many p (fun i lt => by simp [fill, lt]) _

noncomputable def run (P : Prices) : Trader Claim ℚ :=
  fun n => (policy many p (digit n (P n (leg p.side n)))).toTrader P n

theorem run_eq (P : Prices) (n : ℕ) :
    run many p P n = (output many p P n (digit n (P n (leg p.side n)))).toPortfolio P := by
  rw [run, Policy.toTrader, policy_day]

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
