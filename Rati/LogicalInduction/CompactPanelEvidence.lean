/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelFuture

/-!
# A criterion stated only in terms of evidence and permitted quotes

There are three substantive tests. At a single date, every portfolio
with a floor needs a ceiling. Across two dates, a fixed fraction of
possible gains over any floor must persist. Across many dates, the
total tolerance for finite portfolio tests must be bounded.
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

def Priceable (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  (∀ n, (D n).Nonempty) ∧ (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
    ((∀ n, (W.atDay n).Nonempty) → Persists W eval ∧ FutureBudget W eval D)

theorem Individual.filled (ok : Individual W eval D) : ∀ n, (D n).Nonempty := by
  obtain ⟨P, fit, _⟩ := ok .zero fun P n w _ => by
    simp [worldProfit, dayProfit, ExprStrategy.zero, ExprStrategy.toTrader,
      DayStrategy.toPortfolio_zero]
  exact fun n => ⟨P n, fit n⟩

theorem Individual.priceable (contracts : Contracts W eval)
    (gaps : ∀ᶠ n in atTop, Gaps (D n)) (ok : Individual W eval D) :
    Priceable W eval D := by
  refine ⟨ok.filled, ok.finiteUpside, fun live => ?_⟩
  obtain ⟨_, fund⟩ := (exists_dailyFunding_iff live).mpr contracts
  exact ⟨persists_of_safe (ok.secure live gaps fund), ok.future live contracts⟩

/-- For necessity with one universal market no restrictions on
the row sets are needed. -/
theorem UniversalMarket.priceable (contracts : Contracts W eval)
    (ok : UniversalMarket W eval D) : Priceable W eval D := by
  refine ⟨ok.individual.filled, ok.individual.finiteUpside, fun live => ?_⟩
  have pass := ok.individual.future live contracts
  obtain ⟨_, _, safe⟩ := ok
  exact ⟨persists_of_safe safe, pass⟩

/-- This direction allows the halving time to depend on the
starting date. -/
theorem Priceable.universal (all : UniformlyResolves W eval)
    (grid : ∀ᶠ n in atTop, Grid (D n)) (ok : Priceable W eval D) :
    UniversalMarket W eval D := by
  obtain ⟨filled, cap, tail⟩ := ok
  by_cases live : ∀ n, (W.atDay n).Nonempty
  case neg => exact (stopped live).mpr ⟨filled, cap⟩
  obtain ⟨keep, pass⟩ := tail live
  obtain ⟨f, rule⟩ := all.horizon (e := fun i => (1 / 2 : ℚ) ^ (i+1)) (fun _ => by positivity)
  obtain ⟨Q, sample⟩ := samples_exist live eval f
  exact Budget.safe_market grid (rule.safe half_cost all.resolves cap keep sample)
    ((future_iff rule half_cost sample live).mp pass)

theorem Priceable.select (all : UniformlyResolves W eval)
    (bounded : ∃ t, Bounded (W.atDay t) eval) (ok : Priceable W eval D) :
    Selects C V W eval D := by
  obtain ⟨filled, cap, tail⟩ := ok
  by_cases live : ∀ n, (W.atDay n).Nonempty
  case neg => exact ((stopped live).mpr (And.intro filled cap)).select
  exact (tail live).2.select bounded live all cap (tail live).1

theorem evidence_iff (contracts : Contracts W eval) (grid : ∀ᶠ n in atTop, Grid (D n)) :
    UniversalMarket W eval D ↔ Priceable W eval D :=
  ⟨UniversalMarket.priceable contracts, Priceable.universal contracts.uniform grid⟩

theorem evidence_attack (contracts : Contracts W eval)
    (gaps : ∀ᶠ n in atTop, Gaps (D n)) (bad : ¬ Priceable W eval D) :
    ∃ z, Risk.Backed W eval z ∧ Forces W eval D z := by
  by_cases live : ∀ n, (W.atDay n).Nonempty
  · obtain ⟨f, rule⟩ := contracts.horizon
    obtain ⟨Q, sample⟩ := samples_exist live eval f
    have paid := funding contracts rule half_cost sample
    refine obstruction live gaps paid ?_
    rintro ⟨cap, deep, pass⟩
    exact bad ⟨pass.1, cap, fun _ => ⟨persists_of_safe (paid.safe_iff.mpr ⟨cap, deep⟩),
      (future_iff rule half_cost sample live).mpr pass⟩⟩
  by_cases filled : ∀ n, (D n).Nonempty
  · exact unbounded (fun cap => bad ⟨filled, cap, fun h => (live h).elim⟩)
  refine ⟨.zero, fun P n w _ => ?_, fun _ => ⟨0, fun P fit =>
    (filled fun i => ⟨P i, fit i⟩).elim⟩⟩
  simp [worldProfit, dayProfit, ExprStrategy.zero, ExprStrategy.toTrader,
    DayStrategy.toPortfolio_zero]

/-- For menus with gaps but without closedness, one still obtains
the precise alternative between a finite-read selector and one
funded obstruction. -/
theorem evidence_criterion [Nonempty (C → V)] (contracts : Contracts W eval)
    (bounded : ∃ t, Bounded (W.atDay t) eval) (gaps : ∀ᶠ n in atTop, Gaps (D n)) :
    (Individual W eval D ↔ Priceable W eval D) ∧
    (Joint W eval D ↔ Priceable W eval D) ∧
    (Selects C V W eval D ↔ Priceable W eval D) ∧
    ((∃ z, Risk.Backed W eval z ∧ Forces W eval D z) ↔ ¬ Priceable W eval D) := by
  have sel : Priceable W eval D → Selects C V W eval D :=
    Priceable.select contracts.uniform bounded
  have need : Individual W eval D → Priceable W eval D := Individual.priceable contracts gaps
  exact ⟨⟨need, fun ok => (sel ok).joint.individual⟩,
    ⟨fun h => need h.individual, fun ok => (sel ok).joint⟩, ⟨fun h => need h.joint.individual, sel⟩,
    ⟨fun ⟨_, low, high⟩ ok => (sel ok).joint.individual.reject low high,
      evidence_attack contracts gaps⟩⟩

/-- With local upside and persistence in hand even the gap assumption
drops. Negative instances now allow uniform gains on every live world. -/
theorem future_criterion [Nonempty (C → V)] (live : ∀ n, (W.atDay n).Nonempty)
    (contracts : Contracts W eval) (bounded : ∃ t, Bounded (W.atDay t) eval)
    (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ) (keep : Persists W eval) :
    (Individual W eval D ↔ FutureBudget W eval D) ∧
    (Joint W eval D ↔ FutureBudget W eval D) ∧
    (Selects C V W eval D ↔ FutureBudget W eval D) ∧
    ((∃ z, Risk.Backed W eval z ∧ Wins W eval D z) ↔ ¬ FutureBudget W eval D) := by
  have sel : FutureBudget W eval D → Selects C V W eval D :=
    FutureBudget.select bounded live contracts.uniform cap keep
  have need : Individual W eval D → FutureBudget W eval D := Individual.future live contracts
  exact ⟨⟨need, fun ok => (sel ok).joint.individual⟩,
    ⟨fun h => need h.individual, fun ok => (sel ok).joint⟩, ⟨fun h => need h.joint.individual, sel⟩,
    ⟨fun ⟨_, low, high⟩ ok => (sel ok).joint.individual.reject low (high.forces live),
      future_attack live contracts⟩⟩
end Panel

end Rati.LogicalInduction.Compact
