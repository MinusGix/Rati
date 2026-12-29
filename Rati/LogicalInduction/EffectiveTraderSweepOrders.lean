/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderSweepDates

/-!
# One purchase per certificate visit

Skip expensive purchases. Hold a purchase at or below its floor
forever, since it has nonnegative profit in every surviving world.
All other purchases are unwound the next day. Their final losses are
bounded by the assigned summable budgets.
-/

namespace Rati.LogicalInduction.Universal.Effective.Sweep

open Finset
open scoped Groups.Program
open Groups.Program (add_prim le_prim)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {x : Ticket Φ} {w : World} {s i n : ℕ}

private def buy (x : Ticket Φ) (c : ℚ) : Order Φ :=
  if c ≤ x.2.2 + 1 then x.2.1 else []

private def sell (x : Ticket Φ) (c : ℚ) : Order Φ :=
  if c ≤ x.2.2 then [] else Static.undo (buy x c)

private def single (s n : ℕ) (o : Order Φ) := if n = s then o else []

private def orders (x : Ticket Φ) (s : ℕ) (c : ℚ) (n : ℕ) : Order Φ :=
  single s n (buy x c) ++ single (s + 1) n (sell x c)

/-- Each visit has its own account. Neighboring visits may close one
account and open another on the same day. -/
noncomputable def play (P : Market Φ ℚ) (x : Ticket Φ) (s : ℕ) : Trader Φ ℚ :=
  fun n => shares (orders x s (price P x s) n)

theorem before (h : n < s) : play P x s n = 0 := by
  simp [play, orders, single, h.ne, (h.trans (Nat.lt_succ_self _)).ne]

private theorem single_profit (P : Market Φ ℚ) (eval : World → Φ → ℚ)
    (o : Order Φ) (s n : ℕ) (w : World) :
    worldProfit P eval (fun t => shares (single s t o)) w n =
      if s ≤ n then value (eval w) (shares o) - value (P s) (shares o) else 0 := by
  unfold worldProfit
  by_cases h : s ≤ n
  · rw [ite_eq_left h, sum_eq_single_of_mem s (mem_range.mpr (Nat.lt_succ_of_le h))]
    · simp [dayProfit, single, profit_value]
    intro t _ ne
    simp [dayProfit, single, ne]
  rw [ite_eq_right h]
  refine sum_eq_zero fun t ht => ?_
  have ne : t ≠ s := ((Nat.le_of_lt_succ (mem_range.mp ht)).trans_lt (lt_of_not_ge h)).ne
  simp [dayProfit, single, ne]

private theorem profit (P : Market Φ ℚ) (eval : World → Φ → ℚ)
    (x : Ticket Φ) (s n : ℕ) (w : World) :
    worldProfit P eval (play P x s) w n =
      (if s ≤ n then value (eval w) (shares (buy x (price P x s))) -
        value (P s) (shares (buy x (price P x s))) else 0) +
      (if s + 1 ≤ n then value (eval w) (shares (sell x (price P x s))) -
        value (P (s + 1)) (shares (sell x (price P x s))) else 0) := by
  unfold play orders
  simp_rw [shares_append]
  rw [worldProfit_add, single_profit, single_profit]

theorem opening (P : Market Φ ℚ) (eval : World → Φ → ℚ) (x : Ticket Φ) (s : ℕ) (w : World) :
    worldProfit P eval (play P x s) w s =
      if price P x s ≤ x.2.2 + 1 then value (eval w) (shares x.2.1) - price P x s else 0 := by
  by_cases cheap : price P x s ≤ x.2.2 + 1 <;> simp [profit, buy, cheap]
  rfl

private theorem realized (P : Market Φ ℚ) (eval : World → Φ → ℚ)
    (x : Ticket Φ) (w : World) (later : s < n) :
    worldProfit P eval (play P x s) w n =
      if price P x s ≤ x.2.2 then value (eval w) (shares x.2.1) - price P x s
      else if price P x s ≤ x.2.2 + 1 then price P x (s + 1) - price P x s else 0 := by
  rw [profit, ite_eq_left later.le, ite_eq_left (show s + 1 ≤ n from later)]
  by_cases low : price P x s ≤ x.2.2
  · have cheap := low.trans (le_add_of_nonneg_right zero_le_one)
    simp [sell, buy, low, cheap]
    rfl
  by_cases cheap : price P x s ≤ x.2.2 + 1
  · simp only [sell, buy, low, cheap, ite_true, ite_false, Static.shares_undo, value_neg]
    unfold price
    ring
  simp [sell, buy, cheap, low, Static.shares_undo]

private theorem floor (ok : Certified W eval x) (early : x.1 ≤ n) (hw : w ∈ W.atDay n) :
    x.2.2 ≤ value (eval w) (shares x.2.1) := by
  obtain ⟨_, margin, low⟩ := ok
  exact margin.le.trans (low w (W.anti early hw))

theorem opening_bound (P : Market Φ ℚ) (ok : Certified W eval x)
    (early : x.1 ≤ s) (hw : w ∈ W.atDay s) :
    -1 ≤ worldProfit P eval (play P x s) w s := by
  rw [opening]
  split
  · linarith [floor ok early hw]
  norm_num

theorem off_bound (ok : Certified W eval x) (early : x.1 ≤ s) (allow : Ready P x i s)
    (other : s ≠ n) (hw : w ∈ W.atDay n) :
    -blockRisk i ≤ worldProfit P eval (play P x s) w n := by
  have pos : 0 < blockRisk (R := ℚ) i := blockRisk_pos i
  rcases lt_or_gt_of_ne other with later | soon
  · rw [realized _ _ _ _ later]
    split
    · linarith [floor ok (early.trans later.le) hw]
    · next high =>
      have exit := (le_max_iff.mp allow).resolve_left high
      split <;> linarith
  rw [quiet (T := play P x s) (fun _ h => before h) soon]
  linarith

variable [Primcodable Φ]

open Primrec in
private theorem buy_prim : Primrec₂ (buy (Φ := Φ)) :=
  Primrec.ite (le_prim.comp snd (add_prim.comp (snd.comp (snd.comp fst)) (const 1)))
    (fst.comp (snd.comp fst)) (const [])

open Primrec in
private theorem sell_prim : Primrec₂ (sell (Φ := Φ)) :=
  Primrec.ite (le_prim.comp snd (snd.comp (snd.comp fst))) (const [])
    (Static.undo_prim.comp buy_prim)

open Primrec in
private theorem single_prim : Primrec fun v : ℕ × ℕ × Order Φ => single v.1 v.2.1 v.2.2 :=
  Primrec.ite (Primrec.eq.comp (fst.comp snd) fst) (snd.comp snd) (const [])

namespace Plan

variable (a : Plan W eval P)

/-- Pool all visits that could have issued an order by the present date. -/
noncomputable def pool : Trader Φ ℚ :=
  fun n => ∑ i ∈ range (n + 1), play P (a.ticket i) (a.day i) n

open Computable in
theorem scheduled (comp : Computable₂ P) : a.pool ∈ schedules Φ := by
  have tag : Computable (fun v : ℕ × ℕ => a.ticket v.1) := a.tickets.comp fst
  have date : Computable (fun v : ℕ × ℕ => a.day v.1) := a.dates.comp fst
  have cost := (price_computable comp).comp date (fst.comp (snd.comp tag))
  have opening := single_prim.to_comp.comp (date.pair
    (snd.pair (buy_prim.to_comp.comp tag cost)))
  have closing := single_prim.to_comp.comp ((succ.comp date).pair
    (snd.pair (sell_prim.to_comp.comp tag cost)))
  exact diagonal_sum (g := fun i => orders (a.ticket i) (a.day i)
    (price P (a.ticket i) (a.day i))) (list_append.comp opening closing)

end Plan

end Rati.LogicalInduction.Universal.Effective.Sweep
