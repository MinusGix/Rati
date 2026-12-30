/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactCatalogueBound
import Rati.LogicalInduction.CompactExistenceContinuous

/-!
# Does a finer grid fix selection?

Keep the very same continuous programs and compare the binary menu
with all rational unit prices. Then allow arbitrary subdivision
schedules for the fixed grid.
-/

namespace LogicalMarketSearchExamples

open Rati.LogicalInduction
open Compact OpenFrontier Compact.Existence Compact.Existence.Language
open Compact.Profile (Path Bits)

def branch (i : ℕ) := 2 * i + 1

#guard (List.range 4).map (fun n => propose branch n n) == [1/2, 1/4, 1/6, 1/8]
#guard node (digits (propose branch)) 4 == [1, 3, 5, 7]

def accepts (i : ℕ) := decide (i ≠ Encodable.encode [1, 3])

#guard (List.range 5).map (fun j => request accepts () (propose branch) (Nat.pair j 1)) ==
  [false, false, true, false, false]

theorem no_uniform_first_quote :
    ∃ C : Programs ℕ, Described C ∧ Funded (traders C) ∧
      region (traders C) binary = Set.univ ∧ ¬ QuoteRule (traders C) binary (0, 0) ∧
      ∃ P : Bits → Path, (∀ n, Reads fun u => P u n) ∧
        ∀ u, Admits rational (P u) ∧ Protects bits bitPayoff (traders C u) (P u) := by
  obtain ⟨C, _, seen, _, paid, hard, _, _⟩ := first_quote
  exact ⟨C, seen, paid, hard.1, hard.2, seen.rational_path⟩

def mesh (d : ℕ → ℕ) : Prices := fun n _ =>
  Set.range fun j : Fin (d n + 2) => (j.val : ℚ) / ((d n : ℚ) + 1)

theorem fine (d : ℕ → ℕ) : FiniteMenus (mesh d) := fun _ _ => Set.finite_range _

theorem zero (d) (n j : ℕ) : 0 ∈ mesh d n j :=
  ⟨0, by simp⟩

theorem many (d) : (Many (mesh d)).Infinite := by
  apply (Set.infinite_range_of_injective
    (show Function.Injective (fun i : ℕ => (i, i)) from fun _ _ eq => (Prod.mk.inj eq).1)).mono
  rintro _ ⟨n, rfl⟩
  refine ⟨0, zero d n n, 1, ⟨⟨d n + 1, Nat.lt_succ_self _⟩, ?_⟩, zero_ne_one⟩
  simp [div_self (show (d n : ℚ) + 1 ≠ 0 by positivity)]

/-- Only permit the fresh quote to be chosen from a prescribed
finite list at each date. The subdivisions may grow arbitrarily fast. -/
theorem no_prior_precision (schedule : ℕ → ℕ → ℕ) :
    ∃ C : Profile.Syntax.Code, Profile.Funded C.toTrader ∧
      ∀ i N (P : Path), (∀ n ≥ N, P n n ∈ mesh (schedule i) n n) →
        ExploitsStream bits bitPayoff P (C.toTrader P) := by
  classical
  obtain ⟨C, paid, win⟩ := Catalogue.eventual fun i n => (fine (schedule i) n n).toFinset
  exact ⟨C, paid, fun i N P h => win P
    ⟨i, N, fun n le => (fine (schedule i) n n).mem_toFinset.mpr (h n le)⟩⟩

theorem all_analytic (d : ℕ → ℕ) (S : Set Bits) :
    Analytic S ↔ ∃ C : Programs ℕ, Described C ∧ Funded (traders C) ∧
      region (traders C) (mesh d) = S :=
  grid_countable (fine d) ⟨fun _ _ => 0, zero d⟩ (many d)

theorem no_market_test_for_failure {I : Type*} [Countable I] (T : Family I)
    (h : Local T) (D : Prices) : region T D ≠ (region (bet request) rational)ᶜ := by
  rw [universal.2.2.2.1]
  exact no_dual h D

end LogicalMarketSearchExamples
