/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameReply

/-!
# From a winning game to one funded expression strategy

Induction on the winning predicate compresses all permitted
branches to a common finite deadline. Since starting capital can
be arbitrarily small, rescaling gives any desired gain. Pooling
these delayed strategies requires only finitely many orders per day.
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

theorem Wins.compile (h : Wins W eval D n a)
    (grids : ∀ i ≥ n, Panel.Grid (D i)) (solvent : Solvent W eval n a) :
    Reply W eval D n a (fun _ => True) := by
  refine h (fun i b => n ≤ i → Ready W eval D i b) ?_ le_rfl solvent
  intro i x turn late valid
  let good (y : Gamble Φ ℚ) := Solvent W eval i y ∧
    (High W eval i y ∨ Ready W eval D (i+1) y)
  have choices (p) (hp : p ∈ D i) : ∃ y, good y ∧ value y p < value x p := by
    obtain ⟨y, floor, cheap, win⟩ := turn p hp
    exact ⟨y, ⟨floor, win.imp_right fun next => next (late.trans (Nat.le_succ _))⟩, cheap⟩
  obtain ⟨F, inside, all⟩ := cover (grids i late) choices
  obtain ⟨u, N, idle, low, high⟩ := replies (grids i late) valid F
    (fun y hy => offer x (inside y hy).1 (inside y hy).2)
  exact ⟨u, N, idle, fun P _ => low P, fun P fit _ => high P fit (all _ (fit i))⟩

theorem Wins.target (B : ℚ) (pos : 0 < B)
    (grids : ∀ i ≥ n, Panel.Grid (D i))
    (h : Wins W eval D n ((B + 1)⁻¹, 0)) :
    ∃ z, Risk.Backed W eval z ∧ Idle n z ∧
      ∃ N, ∀ P : Market Φ ℚ, Panel.Fits D P →
        ∃ t < N, ∃ w ∈ W.atDay t, B < worldProfit P eval (z.toTrader P) w t := by
  have cp : 0 < B + 1 := by positivity
  obtain ⟨u, N, idle, low, high⟩ := h.compile grids (fun w _ => by
    rw [value_cash]; exact (inv_pos.mpr cp).le)
  let v := u.constScale (B + 1)
  have quiet : Idle n v := fun i hi => by
    simp [v, ExprStrategy.constScale, DayStrategy.constScale, DayStrategy.scale, idle i hi]
  have scale (P : Market Φ ℚ) (t) (w) :
      (B + 1) * gain eval ((B + 1)⁻¹, 0) u P t w =
        1 + worldProfit P eval (v.toTrader P) w t := by
    have eq : v.toTrader P = fun i => (B + 1) • u.toTrader P i :=
      funext (ExprStrategy.toTrader_constScale _ _ _)
    rw [eq, worldProfit_smul, gain, value_cash, mul_add, mul_inv_cancel₀ cp.ne']
  refine ⟨v, fun P t w hw => ?_, quiet, N, fun P fit => ?_⟩
  · rcases lt_or_ge t n with early | late
    · rw [Universal.quiet (fun _ => quiet.quiet P) early]
      norm_num
    linarith only [mul_nonneg cp.le (low P trivial t late w hw), scale P t w]
  obtain ⟨t, _, lt, w, hw, win⟩ := high P fit trivial
  exact ⟨t, lt, w, hw, by linarith only [mul_lt_mul_of_pos_left win cp, scale P t w]⟩

theorem attack (grid : ∀ᶠ n in Filter.atTop, Panel.Grid (D n)) (bad : ¬ Viable W eval D) :
    ∃ z, Risk.Backed W eval z ∧ Panel.Forces W eval D z := by
  by_cases filled : ∀ n, (D n).Nonempty
  case neg =>
    refine ⟨.zero, fun P n w _ => ?_, fun _ => ⟨0, fun P fit =>
      (filled fun i => ⟨P i, fit i⟩).elim⟩⟩
    simp [worldProfit, dayProfit, ExprStrategy.zero, ExprStrategy.toTrader,
      DayStrategy.toPortfolio_zero]
  by_cases finite : ∀ n, FiniteUpside (W.atDay n) eval Set.univ
  case neg => exact Panel.unbounded finite
  obtain ⟨a, after⟩ := Filter.eventually_atTop.1 grid
  apply Risk.pool_for (test := Panel.Fits D)
  intro m B pos
  let n := max m a
  have win : Wins W eval D n ((B + 1)⁻¹, 0) :=
    of_not_not fun miss => bad ⟨filled, finite, n, _, by positivity, miss⟩
  obtain ⟨z, low, quiet, force⟩ := win.target B pos
    (fun i le => after i ((le_max_right ..).trans le))
  exact ⟨z, low, fun i hi => quiet i (hi.trans_le (le_max_left ..)), force⟩

end Game

end Rati.LogicalInduction.Compact
