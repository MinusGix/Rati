/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameAccess

/-!
# Pooling wins with no uniform deadline

Account i starts at date i with risk allowance 2 to the power
minus i minus one. All earlier accounts can keep trading forever.
At each date only finitely many accounts have entered.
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

variable {z u : Strategy Φ} {mode : View Φ} {A : Set (Φ → ℚ)} {b : Gamble Φ ℚ}

open Universal (blockRisk)

noncomputable def launch (f : Family Φ) : Strategy Φ :=
  fun P t => ∑ i ∈ range (t + 1), f i P t

theorem launch_legal (run : ∀ i, Legal mode (f i)) : Legal mode (launch f) := by
  constructor
  · intro P Q t eq
    exact sum_congr rfl fun i _ => (run i).causal P Q t eq
  · intro h t x
    obtain ⟨F, read⟩ := Reads.finite (u := fun i y => f i (Function.curry y) t)
      (fun i => (run i).reads h t) (range (t + 1)) x
    exact ⟨F, fun y agree => sum_congr rfl (read y agree)⟩
  intro t H p v lim
  simp only [launch]
  generalize range (t + 1) = S
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact .zero
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact ((run i).control t H p v lim).add ih

theorem launch_pay (late : ∀ i, Delayed i (f i))
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) (n : ℕ) :
    worldProfit P eval (launch f P) w n =
      ∑ i ∈ range (n + 1), worldProfit P eval (f i P) w n := by
  simp only [worldProfit, dayProfit, launch, Universal.sum_profit]
  rw [sum_comm (s := range (n + 1)) (t := range (n + 1))
    (f := fun i j => portfolioProfit P eval (f i P j) w j)]
  refine sum_congr rfl fun j hj => sum_subset (range_mono (mem_range.mp hj)) ?_
  intro i _ early
  have lt : j < i := Nat.not_le.mp (fun le => early (mem_range.mpr (Nat.lt_succ_of_le le)))
  simp [late i P j lt]

def Reaches (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (i : ℕ) (z : Strategy Φ) :=
  (∀ P n, ∀ w ∈ W.atDay n, 0 ≤ blockRisk i + worldProfit P eval (z P) w n) ∧
    ∀ P, Panel.Fits D P → ∃ n ≥ i, ∃ w ∈ W.atDay n,
      (i : ℚ) + 1 < blockRisk i + worldProfit P eval (z P) w n

theorem launch_total (late : ∀ i, Delayed i (f i))
    (eval : World → Φ → ℚ) (P : Market Φ ℚ) (n : ℕ) (w : World) :
    (∑ i ∈ range (n + 1), (blockRisk i + worldProfit P eval (f i P) w n)) ≤
      1 + worldProfit P eval (launch f P) w n := by
  rw [sum_add_distrib, launch_pay late]
  simp only [blockRisk, Rati.Math.sum_half_pow_succ]
  exact add_le_add_left (sub_le_self _ (by positivity)) _

theorem launch_all (late : ∀ i, Delayed i (f i))
    (reach : ∀ i, Reaches W eval D i (f i)) :
    Funded W eval (launch f) ∧ Defeats W eval D (launch f) := by
  constructor
  · intro P n w hw
    exact neg_le_iff_add_nonneg'.mpr
      ((sum_nonneg fun i _ => (reach i).1 P n w hw).trans (launch_total late eval P n w))
  intro P fit M
  obtain ⟨i, big⟩ := exists_nat_gt M
  obtain ⟨n, le, w, hw, hi⟩ := (reach i).2 P fit
  have result := hi.trans_le ((single_le_sum
    (fun k _ => (reach k).1 P n w hw) (mem_range.mpr (Nat.lt_succ_of_le le))).trans
      (launch_total late eval P n w))
  exact ⟨n, w, hw, by linarith only [big, result]⟩

end Game

end Rati.LogicalInduction.Compact
