/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalComparison

/-!
# Long intervals of persistent disagreement

Failure of uniform contraction supplies arbitrarily late intervals of
length 2^(k+1) where a unit portfolio retains more than half a unit of
spread. A constant shift of prices over this interval, by a difference
of two surviving payoff vectors times 2^-(k+1), costs at least half a
unit to track. Each individual shift becomes arbitrarily small.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {i j k : ℕ}

/-- Disjoint intervals with a portfolio and two witnesses for each. -/
structure Pulse (W : WorldStream World) (eval : World → Φ → R) where
  start : ℕ → ℕ
  high : ℕ → World
  low : ℕ → World
  test : Trader Φ R
  ordered : ∀ k, start k + 2 ^ (k + 1) ≤ start (k + 1)
  unit : ∀ k, Spread (W.atDay (start k)) eval (test k) 1
  top : ∀ k, high k ∈ W.atDay (start k + 2 ^ (k + 1))
  bottom : ∀ k, low k ∈ W.atDay (start k + 2 ^ (k + 1))
  apart : ∀ k, 1 / 2 < value (eval (high k)) (test k) - value (eval (low k)) (test k)

namespace Pulse

omit [IsStrictOrderedRing R] in
theorem exists_of_failure (bad : ¬ Contracts W eval) : Nonempty (Pulse W eval) := by
  unfold Contracts Spread at bad
  push Not at bad
  have one (k t : ℕ) : ∃ s ≥ t, ∃ q, Spread (W.atDay s) eval q 1 ∧
      ∃ v ∈ W.atDay (s + 2 ^ (k + 1)), ∃ w ∈ W.atDay (s + 2 ^ (k + 1)),
        1 / 2 < value (eval v) q - value (eval w) q := bad _ t
  choose s after q unit v top w bot apart using one
  let seed : ℕ → ℕ := Nat.rec 0 fun k t => s k t + 2 ^ (k + 1)
  exact ⟨⟨fun k => s k (seed k), fun k => v k (seed k), fun k => w k (seed k),
    fun k => q k (seed k), fun k => after (k + 1) (seed (k + 1)), fun k => unit k (seed k),
    fun k => top k (seed k), fun k => bot k (seed k), fun k => apart k (seed k)⟩⟩

variable (D : Pulse W eval) (P : Market Φ R)

def stop (k : ℕ) : ℕ := D.start k + 2 ^ (k + 1)

def Active (k i : ℕ) : Prop := D.start k ≤ i ∧ i < D.stop k

def height (R : Type*) [Field R] (k : ℕ) : R := (1 / 2 : R) ^ (k + 1)

theorem height_pos (k : ℕ) : 0 < height R k := by unfold height; positivity

section Order
omit [IsStrictOrderedRing R]

theorem mono : StrictMono D.start := strictMono_nat_of_lt_succ fun k =>
  (Nat.lt_add_of_pos_right (by positivity)).trans_le (D.ordered k)

theorem before (lt : j < k) : D.stop j ≤ D.start k :=
  (D.ordered j).trans (D.mono.monotone lt)

theorem unique (h : D.Active j i) (g : D.Active k i) : j = k :=
  le_antisymm (le_of_not_gt fun lt => g.2.not_ge ((D.before lt).trans h.1))
    (le_of_not_gt fun lt => h.2.not_ge ((D.before lt).trans g.1))

/-- Apply the same displacement at every date of one interval. -/
noncomputable def market (i : ℕ) : Φ → R := by
  classical
  exact if h : ∃ k, D.Active k i then
    P i + height R h.choose • (eval (D.high h.choose) - eval (D.low h.choose)) else P i

theorem on (h : D.Active k i) :
    D.market P i = P i + height R k • (eval (D.high k) - eval (D.low k)) := by
  have some : ∃ k, D.Active k i := ⟨_, h⟩
  rw [market, dite_eq_left some, D.unique some.choose_spec h]

theorem off (h : ¬ ∃ k, D.Active k i) : D.market P i = P i := by rw [market, dite_eq_right h]

end Order

theorem near (h : D.Active k i) :
    Within (W.atDay i) eval (P i) (D.market P i) (height R k) := by
  rw [D.on P h]
  exact within_shift (W.anti h.2.le (D.top k)) (W.anti h.2.le (D.bottom k)) (height_pos k).le

theorem large (h : D.Active k i) :
    height R k * (1 / 2) ≤ |value (P i) (D.test k) - value (D.market P i) (D.test k)| := by
  rw [abs_sub_comm, D.on P h, value_add_left, add_sub_cancel_left, value_smul_left, value_sub_left]
  exact (mul_le_mul_of_nonneg_left (D.apart k).le (height_pos _).le).trans (le_abs_self _)

variable [Archimedean R]

theorem approaches : Approaches W eval P (D.market P) := by
  intro ε pos
  obtain ⟨j, small⟩ := exists_pow_lt_of_lt_one pos (show (1 / 2 : R) < 1 by norm_num)
  refine ⟨D.start j, fun i hi => ?_⟩
  by_cases active : ∃ k, D.Active k i
  · obtain ⟨k, h⟩ := active
    have le : j ≤ k := le_of_not_gt fun lt => h.2.not_ge ((D.before lt).trans hi)
    exact (D.near P h).mono ((pow_le_pow_of_le_one (by norm_num : (0 : R) ≤ 1 / 2)
      (by norm_num) (le.trans (Nat.le_succ _))).trans small.le)
  rw [D.off P active]
  exact Within.refl _ _ _ pos.le

/-- A finite tracking cost would have small totals on every sufficiently
late interval. Each pulse alone forces at least half a unit of cost. -/
theorem not_close : ¬ Close W eval P (D.market P) := by
  rintro ⟨m, e, ⟨nn, B, bound⟩, near⟩
  obtain ⟨k, hk, quiet⟩ := quiet_tail nn bound m (show (0 : R) < 1 / 4 by norm_num)
  have early : k ≤ D.start k := D.mono.id_le _
  have paid (i) (hi : i ∈ Ico (D.start k) (D.stop k)) : height R k * (1 / 2) ≤ e i := by
    have h : D.Active k i := mem_Ico.mp hi
    have cap := near i (hk.trans (early.trans h.1)) (D.test k) 1 zero_le_one
      ((D.unit k).mono (W.anti h.1))
    exact (D.large P h).trans (by simpa using cap)
  have full := (sum_le_sum paid).trans (quiet _ early _ (Nat.le_add_right ..))
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, stop, Nat.add_sub_cancel_left, Nat.cast_pow,
    Nat.cast_ofNat, height, ← mul_assoc, ← mul_pow] at full
  norm_num at full

end Pulse

end Rati.LogicalInduction.Universal
