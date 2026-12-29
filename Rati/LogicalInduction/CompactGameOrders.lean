/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameCover

/-!
# Translating switches of gamble into self-financing trades

Carry a gamble as the initial endowment. Switching to a cheaper
one leaves the price difference in cash. A price feature can also
split the entire future trading plan between two continuations,
without reading today's price before it is available.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

variable {b : Gamble Φ ℚ} {x : ExpressibleFeature Φ ℚ}
  {z u : ExprStrategy Φ ℚ} {N : ℕ}

def Idle (n : ℕ) (z : ExprStrategy Φ ℚ) : Prop :=
  ∀ i < n, (z.day i).orders = []

noncomputable def gain (eval : World → Φ → ℚ) (a : Gamble Φ ℚ)
    (z : ExprStrategy Φ ℚ) (P : Market Φ ℚ) (t : ℕ) (w : World) :=
  value a (eval w) + worldProfit P eval (z.toTrader P) w t

def Hits (W : WorldStream World) (eval : World → Φ → ℚ) (n N : ℕ)
    (a : Gamble Φ ℚ) (z : ExprStrategy Φ ℚ) (P : Market Φ ℚ) :=
  ∃ t, n ≤ t ∧ t < N ∧ ∃ w ∈ W.atDay t, 1 < gain eval a z P t w

theorem Idle.quiet (off : Idle n z) (P : Market Φ ℚ) (early : i < n) :
    z.toTrader P i = 0 := by
  simp [ExprStrategy.toTrader, DayStrategy.toPortfolio, off i early]

theorem Idle.add (left : Idle n z) (right : Idle n u) : Idle n (z.add u) := by
  intro i hi
  simp [ExprStrategy.add, DayStrategy.add, left i hi, right i hi]

theorem Idle.same (off : Idle n z) (P : Market Φ ℚ) (early : i < n)
    (eval : World → Φ → ℚ) (a : Gamble Φ ℚ) (w : World) :
    gain eval a z P i w = value a (eval w) := by
  rw [gain, Universal.quiet (fun _ => off.quiet P) early, add_zero]

theorem gain_add (a : Gamble Φ ℚ) (z u : ExprStrategy Φ ℚ)
    (P : Market Φ ℚ) (t : ℕ) (w : World) :
    gain eval a (z.add u) P t w = gain eval a z P t w +
      worldProfit P eval (u.toTrader P) w t := by
  have eq : (z.add u).toTrader P = fun i => z.toTrader P i + u.toTrader P i :=
    funext (ExprStrategy.toTrader_add _ _ _)
  rw [gain, gain, eq, worldProfit_add, add_assoc]

theorem switch (n : ℕ) (eval : World → Φ → ℚ) (a b : Gamble Φ ℚ)
    (z : ExprStrategy Φ ℚ) (late : Idle (n + 1) z) :
    ∃ u, Idle n u ∧ ∀ P : Market Φ ℚ, ∀ t ≥ n, ∀ w,
      gain eval a u P t w = gain eval b z P t w + (value a (P n) - value b (P n)) := by
  let T : Trader Φ ℚ := fun i => if n = i then b.2 + -a.2 else 0
  obtain ⟨s, quiet, runs⟩ := Panel.script T (fun _ => .const 1) (fun _ => Nat.zero_le _)
  have idle : Idle n s := fun i hi => quiet i (ite_eq_right (ne_of_gt hi))
  refine ⟨s.add z, idle.add (fun i hi => late i (Nat.lt_succ_of_lt hi)), fun P t ht w => ?_⟩
  rw [gain_add, gain, gain]
  have one : worldProfit P eval (s.toTrader P) w t =
      portfolioProfit P eval (b.2 + -a.2) w n := by
    unfold worldProfit
    rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le ht))]
    · simp [dayProfit, runs, T, ExpressibleFeature.eval]
    intro i _ ne
    simp [dayProfit, runs, T, ne.symm]
  rw [one, Universal.profit_value, Universal.value_add, Universal.value_add,
    Universal.value_neg, Universal.value_neg]
  simp only [value, Universal.value]
  ring

theorem scale (legal : x.rank ≤ n) (idle : Idle n z) :
    ∃ y, Idle n y ∧ ∀ P : Market Φ ℚ, ∀ i,
      y.toTrader P i = x.eval P • z.toTrader P i := by
  let y : ExprStrategy Φ ℚ := {
    day := fun i => if n ≤ i then (z.day i).scale x else .zero
    causal := fun i => by
      split
      · next le => exact DayStrategy.rank_scale_le _ _ (legal.trans le) (z.causal i)
      exact Nat.zero_le _ }
  refine ⟨y, fun i hi => by simp [y, hi.not_ge, DayStrategy.zero], fun P i => ?_⟩
  rcases le_or_gt n i with late | early
  · simpa [y, late, ExprStrategy.toTrader] using DayStrategy.toPortfolio_scale x (z.day i) P
  rw [idle.quiet P early, smul_zero]
  simp [y, early.not_ge, ExprStrategy.toTrader, DayStrategy.toPortfolio_zero]

theorem blend (eval : World → Φ → ℚ) (a : Gamble Φ ℚ) (legal : x.rank ≤ n)
    (left : Idle n z) (right : Idle n u) :
    ∃ y, Idle n y ∧ ∀ P : Market Φ ℚ, ∀ t w, gain eval a y P t w =
      x.eval P * gain eval a z P t w + (1 - x.eval P) * gain eval a u P t w := by
  let h := ExpressibleFeature.sub (.const 1) x
  have rank : h.rank ≤ n := by simp [h, ExpressibleFeature.rank, legal]
  obtain ⟨v, iv, lv⟩ := scale legal left
  obtain ⟨s, is, rs⟩ := scale rank right
  refine ⟨v.add s, iv.add is, fun P t w => ?_⟩
  rw [gain_add, gain, gain, gain, funext (lv P), funext (rs P), worldProfit_smul,
    worldProfit_smul]
  simp only [h, ExpressibleFeature.eval_sub, ExpressibleFeature.eval]
  ring

end Game

end Rati.LogicalInduction.Compact
