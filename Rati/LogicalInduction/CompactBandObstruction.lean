/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandGuard
import Rati.LogicalInduction.CompactBandPacking
import Rati.LogicalInduction.CompactBandSettled

/-!
# Failure of the price conditions gives one funded strategy

On unsettled claims, use disjoint exposure intervals to transport
the moving counter into the original market. On claims whose
payoffs are already known, a single price gap pays for the trade.
Both strategies have a finite deadline independent of the path.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Band

open Profile (Bits Path)
open Profile.Syntax (Code Feature Legal)
open OpenFrontier Universal.Effective
open Adaptive (Policy)
open Rati.LogicalInduction.Compact.Existence (Admits Prices)
variable {D : Prices} {A : Set ℚ} {P : Path} {u : Bits}
  {k i n : ℕ} {c : ℚ}
open Universal (FiniteCost)
variable {M : ℕ → Set ℚ} {a : ℕ → ℚ} {l r : ℚ}

/-- Every cell has a quote, pre-settlement gaps share a finite
budget, and settled claims eventually admit arbitrary accuracy. -/
def Viable (D : Prices) :=
  (∀ n j, (D n j).Nonempty) ∧ Room D ∧ Settled D

theorem obstruction (lack : ¬ Viable D) :
    ∃ C : Code, Profile.Funded C.toTrader ∧
      ∀ B : ℚ, ∃ N : ℕ, ∀ P : Path, Admits D P → Peaks P (C.toTrader P) B N := by
  by_cases old : Settled D
  · by_cases room : Room D
    · have empty : ¬ ∀ n j, (D n j).Nonempty := fun all => lack ⟨all, room, old⟩
      refine ⟨_, Counter.funded (test (fun n => D n n)) (fun _ => none),
        fun _ => ⟨0, fun P allowed => ?_⟩⟩
      exact (empty (fun n j => ⟨P n j, allowed n j⟩)).elim
    obtain ⟨s, t, plan, holes⟩ := itinerary room
    obtain ⟨r, ok, fund, due⟩ := Counter.diagonal holes
    obtain ⟨C, safe, high⟩ := transport_peaks plan ok fund
    refine ⟨C, safe, fun B => ?_⟩
    obtain ⟨N, hit⟩ := due B
    exact ⟨s N, fun P fit => high P B N (hit _ fun i => fit (s i) (t i))⟩
  exact stale old

theorem wins (lack : ¬ Viable D) :
    ∃ C : Code, Profile.Funded C.toTrader ∧ ∀ P : Path, Admits D P →
      ExploitsStream bits bitPayoff P (C.toTrader P) := by
  obtain ⟨C, fund, high⟩ := obstruction lack
  refine ⟨C, fund, fun P fit => ⟨⟨1, fund P⟩, fun B => ?_⟩⟩
  obtain ⟨_, pay⟩ := high B
  obtain ⟨n, _, win⟩ := pay P fit
  exact ⟨n, win⟩

end Band

end Rati.LogicalInduction.Compact
