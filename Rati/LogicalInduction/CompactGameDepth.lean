/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameCredit

/-!
# The price-first defense requires a center immediately

Even one turn against a trader who sees the price forces the
quote to cover a fixed share of every nonnegative payoff. In a
stationary problem this is both necessary and sufficient.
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

open Universal (Centered)

variable {s : Set World} {A : Set (Φ → ℚ)}

/-- The player can buy the normalized book and a little extra cash. -/
theorem Defends.covers (ok : Defends W eval D n (c, 0) p) (pos : 0 < c)
    (sol : Solvent W eval n a) (w) (hw : w ∈ W.atDay n) :
    c * value a (eval w) ≤ value a p := by
  by_contra! short
  have nonneg := ok.nonneg ⟨w, hw⟩ sol
  have paid := nonneg.trans_lt short
  have big := pos_of_mul_pos_right paid pos.le
  let t := (value a (eval w))⁻¹
  have cheap : t * value a p < c := by
    unfold t
    rw [inv_mul_lt_iff₀ big, mul_comm]
    exact short
  let d := (c - t * value a p) / 2
  have dp : 0 < d := half_pos (sub_pos.mpr cheap)
  let b : Gamble Φ ℚ := t • a + (d, 0)
  have low : Solvent W eval n b := by
    intro v hv
    rw [show b = t • a + (d, 0) from rfl, value_add, value_scale, value_cash]
    exact add_nonneg (mul_nonneg (inv_pos.mpr big).le (sol v hv)) dp.le
  have cost : value b p < value (c, 0) p := by
    unfold b
    rw [value_add, value_scale, value_cash, value_cash]
    unfold d
    linarith only [cheap]
  have le := (ok.2 b low cost).1 w hw
  unfold b t at le
  rw [value_add, value_scale, value_cash, inv_mul_cancel₀ big.ne'] at le
  exact (lt_add_of_pos_right _ dp).not_ge le

theorem Defends.center (ok : Defends W eval D n (c, 0) p) (pos : 0 < c) :
    Centered (W.atDay n) eval p (c⁻¹ - 1) := by
  rw [centered_iff, sub_add_cancel]
  intro a sol w hw
  rw [le_inv_mul_iff₀ pos]
  exact ok.covers pos sol w hw

theorem center_of_safe (safe : ¬ Wins W eval D n (c, 0)) (pos : 0 < c) :
    ∃ p ∈ D n, Centered (W.atDay n) eval p (c⁻¹ - 1) := by
  obtain ⟨r, ok⟩ := exists_defense W eval D
  exact ⟨_, (ok _ _ safe).1, (ok _ _ safe).center pos⟩

theorem center_defense (pos : 0 < c) (cheap : value a p ≤ c)
    (all : ∀ i ≥ n, p ∈ D i ∧ Centered (W.atDay i) eval p (c⁻¹ - 1)) :
    ¬ Wins W eval D n a := by
  intro h
  apply h (fun i b => n ≤ i → value b p ≤ c → False) _ le_rfl cheap
  intro i b hit le paid
  obtain ⟨fit, center⟩ := all i le
  obtain ⟨z, sol, cost, high | later⟩ := hit p fit
  · obtain ⟨w, hw, gt⟩ := high
    have lim := centered_iff.mp center z sol w hw
    rw [sub_add_cancel, le_inv_mul_iff₀ pos] at lim
    exact (mul_lt_mul_of_pos_left gt pos).not_ge (by
      rw [mul_one]
      exact lim.trans (cost.le.trans paid))
  exact later (le.trans (Nat.le_succ _)) (cost.le.trans paid)

theorem stationary_credit (pos : 0 < c) :
    (¬ Wins (.const s) eval (fun _ => A) n (c, 0)) ↔
      ∃ p ∈ A, Centered s eval p (c⁻¹ - 1) := by
  refine ⟨fun h => center_of_safe h pos, ?_⟩
  rintro ⟨p, fit, center⟩
  exact center_defense (p := p) pos (by simp) fun _ _ => ⟨fit, center⟩

end Game

end Rati.LogicalInduction.Compact
