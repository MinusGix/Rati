/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandFold
import Rati.LogicalInduction.CompactBandPackingIff
import Rati.LogicalInduction.CompactBandFixed

/-!
# An exact price criterion on the stream of fresh claims

Every funded static program has an admissible market exactly when
each countable family of adaptive policies does. In the positive
case whole market rows can be selected by finite observation of
the policy descriptions. In the negative case one funded program
forces each target before a path-independent deadline.

Menus can vary independently with trading date and claim. No price
bounds, common denominator, closure or computability are assumed.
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
open Uniform (Supplies Screen)
variable {C V : Type*} {m : ℕ}

open Moving (QuoteMap)
open Uniform (Selects)

theorem Viable.fold (ok : Viable D) :
    ∃ m, ∃ b : ℕ → ℕ → ℚ, Viable (narrow D b) ∧ ∀ n ≥ m, ∀ j ≥ n, b n j = 1 := by
  obtain ⟨nonempty, room, k, precise⟩ := ok
  obtain ⟨m, after, late⟩ := room.eventually k
  have cell (n j : ℕ) : ∃ b, (inside (D n j) b).Nonempty ∧
      (m ≤ n → j < n → close (inside (D n j) b)) ∧ (m ≤ n → n ≤ j → b = 1) := by
    rcases lt_or_ge n m with early | hn
    · obtain ⟨p, fit⟩ := nonempty n j
      refine ⟨1 - p, ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa⟩, ?_, ?_⟩ <;>
        exact fun le => (early.not_ge le).elim
    rcases lt_or_ge j n with old | openNow
    · obtain ⟨b, near⟩ := reflect (precise n (after.trans hn) j old)
      obtain ⟨p, fit, _⟩ := near 1 one_pos
      exact ⟨b, ⟨p, fit⟩, fun _ _ => near, fun _ le => (old.not_ge le).elim⟩
    exact ⟨1, late n hn j openNow, fun _ lt => (lt.not_ge openNow).elim, fun _ _ => rfl⟩
  choose b fit near one using cell
  have unchanged (n) (hn : m ≤ n) (j) (hj : n ≤ j) := one n j hn hj
  exact ⟨m, b, ⟨fit, room.narrow unchanged, m, fun n hn j hj => near n j hn hj⟩, unchanged⟩

theorem Viable.select (ok : Viable D) : Selects C V bits bitPayoff D := by
  obtain ⟨m, b, good, openNow⟩ := ok.fold
  let f : QuoteMap ℕ ℕ := ⟨fun _ j => j, b⟩
  have unitMenus : UnitMenus (narrow D b) := fun _ _ _ fit => fit.1
  apply Uniform.Supplies.relabel (m := m) f _ _ _ (good.supply unitMenus)
  · exact fun j => ⟨1, fun w hw =>
      (abs_of_nonneg (unit w hw j).1).trans_le (unit w hw j).2⟩
  · intro n late w live j
    change bitPayoff w j = 1 - b n j * (1 - bitPayoff w j)
    rcases lt_or_ge j n with old | current
    · simp [bitPayoff, live j old]
    simp [openNow n late j current]
  exact fun _ fit n j => (fit n j).2

def Individual (D : Prices) :=
  ∀ C : Code, Profile.Funded C.toTrader →
    ∃ P : Path, Admits D P ∧ ¬ ExploitsStream bits bitPayoff P (C.toTrader P)

def Joint (D : Prices) :=
  ∀ e : ℕ → Policy ℕ, ∃ P : Path, Admits D P ∧
    Protects bits bitPayoff (fun k => (e k).toTrader) P

theorem select_joint [Nonempty (C → V)] (h : Selects C V bits bitPayoff D) : Joint D := by
  intro e
  obtain ⟨u⟩ := ‹Nonempty (C → V)›
  obtain ⟨P, _, fit, safe⟩ := h (fun _ => e) (fun _ _ _ => Reads.const _)
  exact ⟨P u, fit u, safe u⟩

theorem joint_individual (h : Joint D) : Individual D := by
  intro C _
  obtain ⟨P, fit, safe⟩ := h fun _ => Policy.ofStrategy C
  exact ⟨P, fit, protects_iff.mp safe 0⟩

theorem viable_iff_individual : Viable D ↔ Individual D := by
  refine ⟨fun ok => joint_individual (select_joint (C := ℕ) (V := Bool) ok.select), fun h => ?_⟩
  by_contra bad
  obtain ⟨C, fund, defeat⟩ := wins bad
  obtain ⟨P, fit, safe⟩ := h C fund
  exact safe (defeat P fit)

theorem viable_iff_joint : Viable D ↔ Joint D :=
  ⟨fun ok => select_joint (C := ℕ) (V := Bool) ok.select,
    fun h => viable_iff_individual.mpr (joint_individual h)⟩

theorem viable_iff_selects [Nonempty (C → V)] :
    Viable D ↔ Selects C V bits bitPayoff D :=
  ⟨Viable.select, fun h => viable_iff_joint.mpr (select_joint h)⟩

theorem constant_iff : Viable (constant A) ↔ NearOne A := by
  rw [viable_iff_individual]
  constructor
  · intro h
    apply individual_iff.mp
    intro C fund
    obtain ⟨P, fit, safe⟩ := h C fund
    exact ⟨P, fun n => fit n n, safe⟩
  intro h C _
  obtain ⟨P, fit, _, safe⟩ := adaptive h fun _ => Policy.ofStrategy C
  exact ⟨P, fit, protects_iff.mp safe 0⟩

end Band

end Rati.LogicalInduction.Compact
