/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameObservers
import Rati.LogicalInduction.CompactGameCredit

/-!
# Known payoffs isolate the effect of observation

When a single payoff row is certain from day zero, arbitrary
causal traders require that very row to be permitted on every
sufficiently late date. Exact finite observations require only
agreement with each finite part of it.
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

open Filter

namespace Known

abbrev worlds : WorldStream Unit := .const Set.univ

def pay (p : Φ → ℚ) (_ : Unit) := p

theorem safe (p : Φ → ℚ) : IsLogicalInductorStream worlds (pay p) Set.univ (fun _ => p) := by
  refine Universal.li_of_eventually_centered (N := 0) (K := 1)
    (fun j => ⟨|p j|, fun _ _ => le_rfl⟩) ?_
  intro _ _ q _ w _
  rw [Universal.profit_value, pay, sub_self]
  exact zero_le_one

theorem correct {r c} (h : Defends worlds (pay p) D n (c, 0) r) : p = r := by
  funext j
  have guard (x : ℚ) : 0 ≤ -(x * p j) + x * r j := by
    let y : Gamble Φ ℚ := (-(x * p j), Finsupp.single j x)
    have eq (s) : value y s = -(x * p j) + x * s j :=
      congrArg (-(x * p j) + ·) (Universal.value_single _ _ _)
    rw [← eq]
    apply h.nonneg ⟨(), trivial⟩
    intro w _
    rw [eq, pay, neg_add_cancel]
  linarith only [guard 1, guard (-1)]

theorem viable_iff :
    Viable worlds (pay p) D ↔ (∀ n, (D n).Nonempty) ∧ ∀ᶠ n in atTop, p ∈ D n := by
  constructor
  · rintro ⟨filled, _, m, c, pos, no⟩
    obtain ⟨rule, good⟩ := exists_defense worlds (pay p) D
    refine ⟨filled, eventually_atTop.mpr ⟨m, fun n late => ?_⟩⟩
    obtain ⟨d, _, h⟩ := start_later no pos late
    have defends := good _ _ h
    exact (correct defends).symm ▸ defends.1
  rintro ⟨filled, tail⟩
  obtain ⟨m, permitted⟩ := eventually_atTop.mp tail
  choose H fit using filled
  let P : Market Φ ℚ := fun n => if m ≤ n then p else H n
  have inside : Panel.Fits D P := by
    intro n
    unfold P
    split
    · exact permitted n ‹_›
    exact fit n
  apply causal_exact.mp
  intro f _
  refine ⟨P, inside, protects_iff.mpr fun k =>
    Replay.preserve (i := m) ?_ (safe p _ trivial)⟩
  intro n late
  simp only [P, ite_eq_left late, sub_self, abs_zero]
  positivity

theorem full_iff : Causal worlds (pay p) D ↔
    (∀ n, (D n).Nonempty) ∧ ∀ᶠ n in atTop, p ∈ D n := causal_exact.trans viable_iff

theorem exact_iff [Countable Φ] : Observers worlds (pay p) D ↔
    (∀ n, (D n).Nonempty) ∧ ∀ᶠ n in atTop, p ∈ hull (D n) := by
  rw [observers_iff, viable_iff]
  refine and_congr_left' ⟨fun non n => ?_, fun non n => (non n).mono subset_hull⟩
  obtain ⟨q, h⟩ := non n
  obtain ⟨r, hr, _⟩ := h ∅
  exact ⟨r, hr⟩

end Known

end Game

end Rati.LogicalInduction.Compact
