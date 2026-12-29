/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelDepth

/-!
# One market for every trading schedule

If the evidence contracts and the permitted rows are eventually
closed grids, testing one backed expression strategy at a time
suffices to obtain one fixed market safe against all schedules.
No protected reference, boundedness, liveness or countable claim
language is assumed. The negative direction supplies one strategy
with a common finite deadline for each gain target.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}


open Filter

/-- One path, chosen before any trader is specified. -/
def UniversalMarket (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) := ∃ P, Fits D P ∧ IsLogicalInductorStream W eval Set.univ P

theorem UniversalMarket.select (h : UniversalMarket W eval D) :
    Selects C V W eval D := by
  obtain ⟨P, fit, safe⟩ := h
  exact fun _ _ => ⟨fun _ => P, fun _ => Reads.const _, fun _ => fit,
    fun _ => protects_iff.mpr fun _ => safe _ trivial⟩

theorem UniversalMarket.individual (h : UniversalMarket W eval D) : Individual W eval D :=
  (h.select (C := ℕ) (V := Bool)).joint.individual

/-- A benchmark can be constructed by looking ahead. The three tests
on it need no restriction on the sizes of the menus or payoff bounds. -/
theorem grid_test (grid : ∀ᶠ n in atTop, Grid (D n))
    (live : ∀ n, (W.atDay n).Nonempty) (fund : DailyFunding W eval Q) :
    UniversalMarket W eval D ↔ (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
      Depth W eval Q ∧ Budget W eval Q D := by
  refine ⟨fun h => ?_, fun ⟨finite, deep, pass⟩ =>
    pass.safe_market grid (fund.safe_iff.mpr ⟨finite, deep⟩)⟩
  have gaps := grid.mono fun _ g => gaps_of_finite g.prices
  exact ⟨h.individual.finiteUpside, (fund.safe_iff.mp
    (h.individual.secure live gaps fund)).2, h.individual.budget live fund⟩

/-- When the live sets end, all restrictions are confined to single
dates. Even a claim unbounded in both directions need not be a problem. -/
theorem stopped (endOfDays : ¬ ∀ n, (W.atDay n).Nonempty) :
    UniversalMarket W eval D ↔ (∀ n, (D n).Nonempty) ∧
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P, fit, safe⟩
    exact ⟨fun n => ⟨P n, fit n⟩, (unrestricted_iff.mp safe).1⟩
  rintro ⟨filled, finite⟩
  obtain ⟨m, gone⟩ := not_forall.mp endOfDays
  have empty (i) (hi : m ≤ i) (w) (hw : w ∈ W.atDay i) : False :=
    gone ⟨w, W.anti hi hw⟩
  choose P fit using filled
  exact ⟨P, fit, unrestricted_iff.mpr ⟨finite, ⟨m, 1, le_rfl, fun i hi _ _ w hw =>
    (empty i hi w hw).elim⟩, m, 0, fun i hi ⟨w, hw⟩ => (empty i hi w hw).elim⟩⟩

theorem grid_attack (contracts : Contracts W eval) (grid : ∀ᶠ n in atTop, Grid (D n))
    (bad : ¬ UniversalMarket W eval D) :
    ∃ z, Risk.Backed W eval z ∧ Forces W eval D z := by
  by_cases live : ∀ n, (W.atDay n).Nonempty
  · obtain ⟨Q, fund⟩ := (exists_dailyFunding_iff live).mpr contracts
    have gaps := grid.mono fun _ g => gaps_of_finite g.prices
    exact obstruction live gaps fund fun ok => bad ((grid_test grid live fund).mpr ok)
  by_cases filled : ∀ n, (D n).Nonempty
  · exact unbounded (fun finite => bad ((stopped live).mpr ⟨filled, finite⟩))
  refine ⟨.zero, fun P n w _ => ?_, fun _ => ⟨0, fun P fit =>
    (filled fun i => ⟨P i, fit i⟩).elim⟩⟩
  simp [worldProfit, dayProfit, ExprStrategy.zero, ExprStrategy.toTrader,
    DayStrategy.toPortfolio_zero]

theorem grid_criterion [Nonempty (C → V)] (contracts : Contracts W eval)
    (grid : ∀ᶠ n in atTop, Grid (D n)) :
    (Individual W eval D ↔ UniversalMarket W eval D) ∧
    (Joint W eval D ↔ UniversalMarket W eval D) ∧
    (Selects C V W eval D ↔ UniversalMarket W eval D) ∧
    ((∃ z, Risk.Backed W eval z ∧ Forces W eval D z) ↔ ¬ UniversalMarket W eval D) := by
  have one (h : Individual W eval D) : UniversalMarket W eval D := by
    by_contra bad
    obtain ⟨_, low, high⟩ := grid_attack contracts grid bad
    exact h.reject low high
  exact ⟨⟨one, UniversalMarket.individual⟩, ⟨fun h => one h.individual, fun ok =>
    (ok.select (C := C) (V := V)).joint⟩, ⟨fun h => one h.joint.individual,
    UniversalMarket.select⟩, ⟨fun ⟨_, low, high⟩ ok => ok.individual.reject low high,
    grid_attack contracts grid⟩⟩

theorem finite_menus [Nonempty (C → V)] (contracts : Contracts W eval)
    {M : ℕ → Φ → Set ℚ} (menus : ∀ᶠ n in atTop, ∀ j, (M n j).Finite) :
    Risk.Classifies C V W eval M (UniversalMarket W eval (product M)) :=
  grid_criterion contracts (menus.mono fun _ finite => product_grid finite)
end Panel

end Rati.LogicalInduction.Compact
