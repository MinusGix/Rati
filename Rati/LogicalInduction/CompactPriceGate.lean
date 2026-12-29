/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderScales
import Rati.LogicalInduction.EffectiveReaderPublish

/-!
# Selecting one trader from the opening row

The first date is reserved for observation. Starting on the next
date the selected trader runs the solvent diagonal rule on fresh
copies. Every other trader stays idle on the entire path. The
one-day shift preserves all marks, including the loss bound of one.
-/

namespace Rati.LogicalInduction.Compact.Price

open OpenFrontier Universal.Effective
open Universal.Effective.Reader (UnitPrices)
open Universal.Effective.Diagonal

abbrev Path := Market ℕ ℚ
abbrev Selector := (ℕ → ℚ) → ℕ

variable {P Q : Path} {n : ℕ}

private def later (P : Path) : Path := fun i j => P (i + 1) (j + 1)

private def amount (P : Path) : ℕ → ℚ
  | 0 => 0
  | i + 1 => Game.quantity Game.racer (later P) i

/-- The winning rule shifted by one day and one claim. -/
noncomputable def active (P : Path) : Trader ℕ ℚ := orders (amount P)

theorem active_zero (P : Path) : active P 0 = 0 := by simp [active, orders, amount]

theorem active_congr (same : ∀ i ≤ n, P i i = Q i i) : active P n = active Q n := by
  cases n with
  | zero => rw [active_zero, active_zero]
  | succ i =>
    have eq (j : ℕ) (le : j ≤ i) : later P j j = later Q j j :=
      same _ (Nat.succ_le_succ le)
    have hist := Game.history_congr (N := i) (fun j hj => eq j hj.le)
    simp only [active, orders, amount, Game.quantity, hist, discount, eq i le_rfl]

private theorem shifted (P : Path) (n : ℕ) {w : ℕ → Bool} (live : w ∈ bits.atDay (n + 1)) :
    worldProfit P bitPayoff (active P) w (n + 1) =
      worldProfit (later P) bitPayoff (Game.trade Game.racer (later P))
        (fun i => w (i + 1)) n := by
  have prior : (fun i => w (i + 1)) ∈ bits.atDay n :=
    fun i hi => live _ (Nat.succ_lt_succ hi)
  have total : mark (discount P) (amount P) (n + 1 + 1) =
      mark (discount (later P)) (Game.quantity Game.racer (later P)) (n + 1) := by
    rw [mark, Finset.sum_range_succ', amount, zero_mul, add_zero]
    rfl
  rw [active, profit _ _ _ live, Game.trade, profit _ _ _ prior, total]
  rfl

theorem active_floor (prices : UnitPrices P) (n : ℕ) (w : ℕ → Bool)
    (live : w ∈ bits.atDay n) : -1 ≤ worldProfit P bitPayoff (active P) w n := by
  cases n with
  | zero => simp [worldProfit, dayProfit, active_zero]
  | succ i =>
    rw [shifted P i live]
    exact Game.solvent_iff.mp Game.racer_spec.1 _ (fun j => prices (j + 1) (j + 1))
      i _ (fun k hk => live _ (Nat.succ_lt_succ hk))

theorem active_exploits (prices : UnitPrices P) : ExploitsStream bits bitPayoff P (active P) := by
  refine ⟨⟨1, active_floor prices⟩, fun M => ?_⟩
  obtain ⟨i, w, live, high⟩ := (Game.racer_exploits (P := later P)
    (fun j => prices (j + 1) (j + 1))).2 M
  let v : ℕ → Bool := fun i => Nat.casesOn (motive := fun _ => Bool) i true w
  have yes : v ∈ bits.atDay (i + 1) := by
    rintro (_ | k) hk
    · rfl
    exact live k (Nat.lt_of_succ_lt_succ hk)
  refine ⟨i + 1, v, yes, ?_⟩
  rw [shifted P i yes]
  exact high

/-- A selector may be any function of prices on the observation date. -/
noncomputable def family (pick : Selector) (i : ℕ) (P : Path) : Trader ℕ ℚ :=
  if pick (P 0) = i then active P else 0

theorem idle (pick : Selector) (i : ℕ) (P : Path) : family pick i P 0 = 0 := by
  unfold family
  split
  · exact active_zero P
  rfl

theorem causal (pick : Selector) (i : ℕ) : IsCausal (family pick i) := by
  intro P Q n past
  rw [family, family, past 0 (Nat.zero_le _)]
  split
  · exact active_congr fun j hj => congrFun (past j hj) _
  rfl

theorem off {pick : Selector} {i : ℕ} (skip : pick (P 0) ≠ i) : family pick i P = 0 :=
  ite_eq_right skip

theorem floor (pick : Selector) (i : ℕ) (prices : UnitPrices P)
    (n : ℕ) (w : ℕ → Bool) (live : w ∈ bits.atDay n) :
    -1 ≤ worldProfit P bitPayoff (family pick i P) w n := by
  unfold family
  split
  · exact active_floor prices _ _ live
  simp [worldProfit, dayProfit]

theorem exploits_iff (pick : Selector) (i : ℕ) (prices : UnitPrices P) :
    ExploitsStream bits bitPayoff P (family pick i P) ↔ pick (P 0) = i := by
  by_cases selected : pick (P 0) = i
  · rw [family, ite_eq_left selected]
    exact iff_of_true (active_exploits prices) selected
  rw [off selected]
  refine iff_of_false (fun gain => ?_) selected
  obtain ⟨n, w, _, high⟩ := gain.2 0
  simp [worldProfit, dayProfit] at high

/-- Exactly one member exploits each path, including any path used
to switch off a specified finite subfamily. -/
theorem unique (pick : Selector) (prices : UnitPrices P) :
    ∃! i, ExploitsStream bits bitPayoff P (family pick i P) :=
  ⟨pick (P 0), (exploits_iff _ _ prices).mpr rfl,
    fun i gain => ((exploits_iff _ i prices).mp gain).symm⟩

end Rati.LogicalInduction.Compact.Price
