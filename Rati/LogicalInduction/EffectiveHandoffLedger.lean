/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffAccounts
import Rati.LogicalInduction.EffectiveHandoffPayoff

/-!
# Separate marks for all readers

At each block opening the two principal accounts have their respective
balances. The assistant at this stage has the auxiliary balance, each
future assistant has its original unit, and every retired account
retains a nonnegative balance. There are no transfers of cash.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable (many : Long h)
variable {w : State} {p : Person}

structure Ledger (a : Account) (b : Person → ℚ) : Prop where
  solvent : ∀ p, 0 ≤ b p
  lead : b .lead = a.gross .left
  current : b .current = a.gross .right
  active : b (.helper a.stage) = a.gross .aux
  future : ∀ j, a.stage < j → b (.helper j) = 1

namespace Ledger

variable {a : Account} {b c : Person → ℚ} {g : Amounts} {up : Prop}

theorem amount (old : Ledger a b) (onDay : p.works a.stage) : b p = a.gross p.role := by
  rcases onDay with rfl | rfl | rfl
  · exact old.active
  · exact old.lead
  exact old.current

theorem update (old : Ledger a b) (good : a.Good)
    (reserve : ∀ j, -a.fee ≤ g j) (up : Prop)
    (eq : ∀ p, c p = b p + if p.works a.stage then a.scale p.role * g p.role else 0) :
    Ledger (a.close g up) c := by
  have paid {p : Person} (yes : p.works a.stage) : c p = a.paid g p.role := by
    rw [eq, ite_eq_left yes, old.amount yes]
    rfl
  have later (j : ℕ) (lt : a.stage < j) : c (.helper j) = 1 := by
    simp [eq, old.future j lt, Person.works, lt.ne']
  constructor
  · intro p
    by_cases yes : p.works a.stage
    · rw [paid yes, Account.paid]
      exact (show 0 ≤ 3 * a.gross p.role / 4 by have := good.pos p.role; positivity).trans
        (good.funded _ (reserve _))
    rw [eq, ite_eq_right yes, add_zero]
    exact old.solvent _
  · rw [Account.close_core a g up _ (by decide)]
    exact paid (p := .lead) (.inr (.inl rfl))
  · rw [Account.close_core a g up _ (by decide)]
    exact paid (p := .current) (.inr (.inr rfl))
  · by_cases advance : up
    · simpa [Account.close, advance] using later (a.stage + 1) (Nat.lt_succ_self _)
    simpa [Account.close, advance, Person.role] using
      paid (p := .helper a.stage) (.inl rfl)
  intro j lt
  exact later _ ((a.stages g up).1.trans_lt lt)

end Ledger

noncomputable def balance (P : Prices) (n : ℕ) (w : State) (p : Person) :=
  1 + ∑ d ∈ range n, dayProfit P payout (run many p P) w d

theorem started (P : Prices) (w : State) (n : ℕ) (p : Person) :
    balance many P (n + 1) w p = 1 + worldProfit P payout (run many p P) w n := rfl

theorem before (p : Person) (w : State) (early : n ≤ (play many P 0).day) :
    balance many P n w p = 1 := by
  unfold balance
  rw [sum_eq_zero, add_zero]
  intro d hd
  refine idle many w ?_
  rintro ⟨⟨j, i⟩, act⟩
  have le := ((growing many P).monotone (Nat.zero_le j)).trans ((play many P j).later i)
  exact (mem_range.mp hd).not_ge (early.trans (le.trans_eq act.2))

theorem balance_step (p : Person) (w : State) (lo : (play many P r).day ≤ n)
    (hi : n ≤ (play many P (r + 1)).day) :
    let q := play many P r
    balance many P n w p = balance many P q.day w p +
      if p.works q.stage then q.mark P p.role w (q.count P n) else 0 := by
  dsimp only [balance]
  rw [← sum_range_add_sum_Ico _ lo, interval many _ _ hi, add_assoc]

theorem opening (prices : UnitPrices P) (live : w ∈ stream.atDay (play many P r).day) :
    Ledger (play many P r).money (balance many P (play many P r).day w) := by
  induction r with
  | zero =>
    have eq := fun p => before many p w (le_refl (play many P 0).day)
    exact ⟨fun p => zero_le_one.trans_eq (eq p).symm, eq _, eq _, eq _, fun _ _ => eq _⟩
  | succ r ih =>
    let q := play many P r
    have cap := good many prices r
    have old := ih (stream.anti (growing many P (Nat.lt_succ_self r)).le live)
    rw [next_money]
    apply old.update cap (q.result prices cap).reserve
    intro p
    have late : q.date (q.last P) < (play many P (r + 1)).day :=
      before_next many (r := r) le_rfl
    have le := (growing many P (Nat.lt_succ_self r)).le
    refine (balance_step many p w le le_rfl).trans ?_
    rw [q.count_full late, q.settled _ P live (separated many P r)]
    rfl

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
