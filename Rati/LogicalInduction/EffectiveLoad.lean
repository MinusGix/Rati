/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMovingGate

/-!
# Pricing missing observations under overlapping exposure

A nonnegative position in each observed claim exposes the trader
to the cumulative unpaid losses in any one live world. The cost
of a sequence of discounts tests only positions obeying that limit.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset

variable {σ World : Type*} {W : WorldStream World} {pay : World → ℕ → ℚ}
  {s : ℕ → ℚ → σ} {a b x : ℕ → ℚ}

/-- Unit payoffs are needed at observation and afterwards. The minimum
zero must be attainable on the observation date. -/
structure OpenDays (W : WorldStream World) (pay : World → ℕ → ℚ) : Prop where
  unit : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ pay w n ∧ pay w n ≤ 1
  zero : ∀ n, ∃ w ∈ W.atDay n, pay w n = 0

def Settles (W : WorldStream World) (pay : World → ℕ → ℚ) : Prop :=
  ∀ i, ∃ n, ∀ w ∈ W.atDay n, pay w i = 1

/-- Total loss from face value is at most one in every possible mark. -/
def Feasible (W : WorldStream World) (pay : World → ℕ → ℚ) (x : ℕ → ℚ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ n, ∀ w ∈ W.atDay n, ∑ i ∈ range (n + 1), x i * (1 - pay w i) ≤ 1

def Cost (W : WorldStream World) (pay : World → ℕ → ℚ) (a : ℕ → ℚ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∃ B, ∀ x, Feasible W pay x → ∀ n, ∑ i ∈ range n, x i * a i ≤ B

/-- A single cutoff works for every feasible position. -/
def Tails (W : WorldStream World) (pay : World → ℕ → ℚ) (a : ℕ → ℚ) : Prop :=
  Cost W pay a ∧ ∀ (m : ℕ) {ε : ℚ}, 0 < ε →
    ∃ n ≥ m, ∀ x, Feasible W pay x → ∀ t ≥ n, ∑ i ∈ Ico n t, x i * a i ≤ ε

/-- After any finite period some fixed fraction of the risk budget
can eventually be used again, uniformly over the worlds then possible.
The waiting time can depend on the position. -/
def Renews (W : WorldStream World) (pay : World → ℕ → ℚ) : Prop :=
  ∃ r : ℚ, 0 < r ∧ r ≤ 1 ∧ ∀ x, Feasible W pay x → ∀ k, ∃ n ≥ k,
    ∀ w ∈ W.atDay n, ∑ i ∈ range k, x i * (1 - pay w i) ≤ 1 - r

def Windows (W : WorldStream World) (pay : World → ℕ → ℚ) (s : ℕ → ℚ → σ) : Prop :=
  ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∃ a : ℕ → ℚ, Cost W pay a ∧
    ∀ n, ∃ b, Signal.DenseAnswer (s n) (a n) c b

/-- Each dated world covers purchases made through its date. -/
def row (pay : World → ℕ → ℚ) (p : ℕ × World) (i : ℕ) : ℚ :=
  if i ≤ p.1 then 1 - pay p.2 i else 0

structure Cover (W : WorldStream World) (pay : World → ℕ → ℚ) (S : Finset ℕ)
    (a : ℕ → ℚ) where
  size : ℕ
  rows : Fin size → ℕ × World
  live : ∀ j, (rows j).2 ∈ W.atDay (rows j).1
  weight : ℚ
  nn : 0 ≤ weight
  covers : ∀ i ∈ S, a i ≤ ∑ j, weight * row pay (rows j) i

def Cover.total {S : Finset ℕ} (z : Cover W pay S a) : ℚ := z.size * z.weight

theorem OpenDays.loss (h : OpenDays W pay) {n i : ℕ} {w : World}
    (hw : w ∈ W.atDay n) (le : i ≤ n) : 0 ≤ 1 - pay w i ∧ 1 - pay w i ≤ 1 :=
  ⟨sub_nonneg.mpr (h.unit i w (W.anti le hw)).2, sub_le_self _ (h.unit i w (W.anti le hw)).1⟩

theorem Feasible.le_one (hx : Feasible W pay x) (h : OpenDays W pay) (i : ℕ) : x i ≤ 1 := by
  obtain ⟨w, hw, zero⟩ := h.zero i
  have single := (single_le_sum (f := fun j => x j * (1 - pay w j))
    (fun j hj => mul_nonneg (hx.1 j) (h.loss hw (Nat.le_of_lt_succ (mem_range.mp hj))).1)
    (mem_range.mpr (Nat.lt_succ_self i))).trans (hx.2 i _ hw)
  simpa [zero] using single

end Rati.LogicalInduction.Universal.Effective.Load
