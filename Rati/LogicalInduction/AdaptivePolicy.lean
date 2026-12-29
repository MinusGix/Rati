/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Proposer

/-!
# Trading policies with a strict separation between choice and execution

A policy sees earlier price vectors and emits today's finite expression list.
It may change both what it trades and which claims it queries. Only the
expressions can read today's quotes. Thus a discontinuous choice based on
yesterday's prices leaves the current market maker problem continuous.

The theorem permits arbitrary functions of the finite sequence of past
vectors, even for an infinite claim type. The optional `Transcript` language
exposes a finite sequence of individual lookups along each execution.
-/

namespace Rati.LogicalInduction.Adaptive

/-- A policy emits a day strategy from the strictly earlier price vectors. -/
structure Policy (Φ : Type*) where
  day : (n : ℕ) → (Fin n → Φ → ℚ) → DayStrategy Φ ℚ
  causal : ∀ n h, (day n h).rank ≤ n

/-- A query tree may use each answer to choose the next claim and date.
All paths terminate. Leaves contain orders of admissible rank. -/
inductive Transcript (Φ : Type*) (n : ℕ) where
  | emit (orders : DayStrategy Φ ℚ) (rank : orders.rank ≤ n)
  | read (d : Fin n) (φ : Φ) (next : ℚ → Transcript Φ n)

variable {Φ World : Type*}

/-- Execute one finite transcript of price reads. -/
def Transcript.run {n : ℕ} (h : Fin n → Φ → ℚ) :
    Transcript Φ n → {s : DayStrategy Φ ℚ // s.rank ≤ n}
  | .emit orders rank => ⟨orders, rank⟩
  | .read d φ next => run h (next (h d φ))

namespace Policy

def ofTranscript (tree : (n : ℕ) → Transcript Φ n) : Policy Φ where
  day n h := (Transcript.run h (tree n)).val
  causal n h := (Transcript.run h (tree n)).property

/-- Embed an ordinary strategy by ignoring the supplied history. -/
def ofStrategy (s : ExprStrategy Φ ℚ) : Policy Φ where
  day n _ := s.day n
  causal n _ := s.causal n

/-- The list of orders at every date along a specified run. -/
def freeze (s : Policy Φ) (P : Market Φ ℚ) : ExprStrategy Φ ℚ where
  day n := s.day n (fun i => P i.val)
  causal n := s.causal n _

@[simp] theorem freeze_ofStrategy (s : ExprStrategy Φ ℚ) (P : Market Φ ℚ) :
    (ofStrategy s).freeze P = s := rfl

/-- All choices through day n are unchanged by a new candidate for day n. -/
theorem freeze_agree (s : Policy Φ) {P Q : Market Φ ℚ} {n : ℕ}
    (h : ∀ d < n, P d = Q d) (d : ℕ) (hd : d ≤ n) :
    (s.freeze P).day d = (s.freeze Q).day d := by
  exact congrArg (s.day d) (funext fun i : Fin d => h i.val (i.isLt.trans_le hd))

/-- Execute the policy directly, making a fresh choice on each date. -/
noncomputable def toTrader (s : Policy Φ) (P : Market Φ ℚ) : Trader Φ ℚ :=
  fun n => (s.day n (fun i => P i.val)).toPortfolio P

theorem isCausal (s : Policy Φ) : IsCausal s.toTrader := by
  intro P Q n h
  change ((s.freeze P).day n).toPortfolio P = ((s.freeze Q).day n).toPortfolio Q
  rw [s.freeze_agree (n := n) (fun d hd => h d hd.le) n le_rfl]
  exact (s.freeze Q).isCausal P Q n h

/-- Portfolio equality through today, even for a candidate market different
from the one used to freeze the order lists. -/
theorem trader_replay (s : Policy Φ) {P Q : Market Φ ℚ} {n : ℕ}
    (h : ∀ d < n, P d = Q d) (d : ℕ) (hd : d ≤ n) :
    (s.freeze P).toTrader Q d = s.toTrader Q d := by
  unfold ExprStrategy.toTrader
  rw [s.freeze_agree h d hd]
  rfl

theorem profit_replay (s : Policy Φ) {P Q : Market Φ ℚ} {n : ℕ}
    (h : ∀ d < n, P d = Q d) (eval : World → Φ → ℚ) (w : World) :
    worldProfit Q eval ((s.freeze P).toTrader Q) w n =
      worldProfit Q eval (s.toTrader Q) w n := by
  unfold worldProfit dayProfit
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [s.trader_replay h d (Nat.le_of_lt_succ (Finset.mem_range.mp hd))]

end Policy

/-- Keep the original policy indices, including inactive policies. -/
def freeze (enum : ℕ → Policy Φ) (P : Market Φ ℚ) (k : ℕ) : ExprStrategy Φ ℚ :=
  (enum k).freeze P

theorem freeze_agree (enum : ℕ → Policy Φ) {P Q : Market Φ ℚ} {n : ℕ}
    (h : ∀ d < n, P d = Q d) (k d : ℕ) (hd : d ≤ n) :
    (freeze enum P k).day d = (freeze enum Q k).day d :=
  (enum k).freeze_agree h d hd

def frozenClass (enum : ℕ → Policy Φ) (P : Market Φ ℚ) : EfficiencyClass Φ ℚ :=
  ⟨Set.range (freeze enum P), freeze enum P, fun _ h => h⟩

theorem frozenClass_eq (enum : ℕ → Policy Φ) (P : Market Φ ℚ) :
    (frozenClass enum P).toTraderClass P = Set.range (fun k => (enum k).toTrader P) := by
  ext T
  constructor
  · rintro ⟨s, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, rfl⟩

end Rati.LogicalInduction.Adaptive
