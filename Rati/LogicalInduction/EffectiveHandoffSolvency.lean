/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffBounds

/-!
# Solvency across every date and every surviving world

Each reader starts with one unit. Every principal reader has enough
liquid capital to fund at most one outstanding purchase. Each other
reader only buys up to an amount that it has already sold.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable (many : Long h)
variable {w : State} {p : Person}

theorem cover (P : Prices) (n : ℕ) (late : (play many P 0).day ≤ n) :
    ∃ r, (play many P r).day ≤ n ∧ n < (play many P (r + 1)).day := by
  have ex : ∃ r, n < (play many P (r + 1)).day := ⟨n, (growing many P).id_le _⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  generalize e : Nat.find ex = j
  cases j with
  | zero => exact late
  | succ i =>
    have lt : i < Nat.find ex := e ▸ Nat.lt_succ_self _
    exact le_of_not_gt (Nat.find_min ex lt)

theorem solvent (prices : UnitPrices P) (p : Person) (live : w ∈ stream.atDay n) :
    -1 ≤ worldProfit P payout (run many p P) w n := by
  suffices 0 ≤ balance many P (n + 1) w p by rw [started] at this; linarith only [this]
  by_cases early : n < (play many P 0).day
  · rw [before many p w early]
    exact zero_le_one
  obtain ⟨r, lo, hi⟩ := cover many P n (le_of_not_gt early)
  let q := play many P r
  have ledger := opening many prices (r := r) (stream.anti lo live)
  rw [balance_step many p w (lo.trans (Nat.le_succ _)) (show n + 1 ≤ _ from hi)]
  split
  next yes =>
    rw [ledger.amount yes]
    exact q.funded prices (good many prices r) p.role live
  rw [add_zero]
  exact ledger.solvent _

/-- The terminal mark is visible before settlement even if the block
is the last one ever traded by this particular helper. -/
theorem peak (prices : UnitPrices P) (up : (play many P r).advance P) :
    let q := play many P r
    ∃ p : Person, (p = .lead ∨ p = .current) ∧
      q.money.scale p.role * stake q.stage ≤
        balance many P (q.finish P + 1) (Relay.downturn (q.finish P)) p := by
  let q := play many P r
  have lo : q.day ≤ q.finish P := q.later _
  have hi : q.finish P < (play many P (r + 1)).day := before_next many (r := r) le_rfl
  have done := Relay.downturn_live (q.finish P)
  have ledger := opening many prices (r := r) (stream.anti lo done)
  obtain ⟨s, core, mark⟩ := q.peak prices (good many prices r) up
  have person : ∃ p : Person, (p = .lead ∨ p = .current) ∧ p.role = s := by
    cases s with
    | left => exact ⟨.lead, .inl rfl, rfl⟩
    | right => exact ⟨.current, .inr rfl, rfl⟩
    | aux => exact (core rfl).elim
  obtain ⟨p, pair, rfl⟩ := person
  have active : p.works q.stage := .inr pair
  refine ⟨p, pair, ?_⟩
  have eq := balance_step many p (Relay.downturn (q.finish P)) (r := r)
    (lo.trans (Nat.le_succ _)) (show q.finish P + 1 ≤ _ from hi)
  change q.money.scale _ * stake q.stage ≤ balance many P (q.finish P + 1) _ _
  rw [eq, ite_eq_left active, ledger.amount active,
    q.count_full (P := P) (n := q.finish P + 1) (Nat.lt_succ_self _)]
  exact mark

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
