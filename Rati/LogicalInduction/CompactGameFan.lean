/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameReduction

/-!
# No countable set of concepts works for every menu

One rational price supports the sequential fan example. Price
(n,m) is encoded so it tends to zero uniformly in m as n grows.
Question f asks whether the price is in the first f(n) entries
of its row. Each question reads just one price.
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

namespace Fan

open Reports Known

abbrev Questions := ℕ → ℕ

def quote (n m : ℕ) : ℚ := 1 / ((Nat.pair n m : ℚ) + 1)

theorem positive (n m) : 0 < quote n m := by unfold quote; positivity

theorem unique {i j n m} (eq : quote i j = quote n m) : i = n ∧ j = m := by
  simpa [quote] using eq

theorem small {ε : ℚ} {n : ℕ} (large : 1 / ε < (n : ℚ)) (pos : 0 < ε) (m) :
    quote n m ≤ ε := by
  rw [quote, div_le_iff₀ (by positivity)]
  have le : (n : ℚ) ≤ Nat.pair n m := by exact_mod_cast Nat.left_le_pair n m
  have big := (div_lt_iff₀ pos).mp large
  nlinarith only [big, mul_le_mul_of_nonneg_left le pos.le, pos]

def hit (f : Questions) (x : ℚ) := ∃ n m, x = quote n m ∧ m < f n

def questions : Reports Unit Questions Prop where
  ask f p := hit f (p ())
  read f := (Reads.get ()).map (hit f)

theorem misses (f) : ¬ questions.ask f 0 := by
  rintro ⟨n, m, eq, _⟩
  exact (positive n m).ne eq

theorem recognizes (f : Questions) (n m : ℕ) :
    questions.ask f (fun _ => quote n m) ↔ m < f n := by
  refine ⟨fun ⟨i, j, eq, less⟩ => ?_, fun lt => ⟨n, m, rfl, lt⟩⟩
  obtain ⟨rfl, rfl⟩ := unique eq
  exact less

def prices (g : Questions) := Set.range fun n : ℕ => fun _ : Unit => quote n (g n)

theorem sees (g : Questions) : (0 : Unit → ℚ) ∉ questions.closure (prices g) := by
  let f : Questions := fun n => g n + 1
  have subset : prices g ⊆ questions.alternatives 0 f := by
    rintro _ ⟨n, rfl⟩ eq
    exact misses f (eq ▸ (recognizes f n _).mpr (Nat.lt_succ_self _))
  intro inside
  apply questions.excluded 0 f
  intro S pass
  obtain ⟨r, fit, ok⟩ := inside S pass
  exact ⟨r, subset fit, ok⟩

theorem diagonal (K : Set Questions) (smallK : K.Countable) :
    ∃ g, (0 : Unit → ℚ) ∈ (questions.restrict K).closure (prices g) := by
  classical
  have := smallK.to_subtype
  obtain ⟨idx, inj⟩ := Countable.exists_injective_nat K
  let F (n) := ((range (n + 1)).finite_toSet.preimage inj.injOn).toFinset
  let g : Questions := fun n => (F n).sup fun j => j.val n
  refine ⟨g, neighborhood.mpr ?_⟩
  intro L S ε pos
  obtain ⟨t, gt⟩ := exists_nat_gt (1 / ε)
  let n := max (L.sup idx) t
  have sz := small (n := n) (gt.trans_le (Nat.cast_le.mpr (le_max_right ..))) pos (g n)
  refine ⟨fun _ => quote n (g n), ⟨⟨n, rfl⟩, ?_⟩, fun _ _ => ?_⟩
  · intro j hj
    have low : idx j ≤ n := (le_sup hj).trans (le_max_left ..)
    have mem : j ∈ F n := by
      apply (Set.Finite.mem_toFinset _).mpr
      exact (mem_range.mpr (Nat.lt_succ_of_le low))
    have le : j.val n ≤ g n := le_sup (f := fun j : K => j.val n) mem
    exact propext ⟨fun h => (le.not_gt ((recognizes j.val n (g n)).mp h)).elim,
      fun h => (misses j.val h).elim⟩
  · simpa [abs_of_pos (positive n (g n))] using sz

/-- Even countably many new questions derived from the full language
miss some stationary menu with known payoff zero. -/
theorem gap {J Y : Type*} [Countable J] {B : Reports Unit J Y}
    (derived : questions.Determines B) :
    ∃ g, B.Joint worlds (pay 0) (fun _ => prices g) ∧
      ∃ z, Legal questions.view z ∧ Funded worlds (pay 0) z ∧
        Defeats worlds (pay 0) (fun _ => prices g) z := by
  obtain ⟨K, countable, forces⟩ := derived.reduce
  obtain ⟨g, same⟩ := diagonal K countable
  exact ⟨g, forces.joint (joint (stationary_iff.mpr same)),
    Reports.attack (fun h => sees g (stationary_iff.mp h))⟩

theorem no_basis {J Y : Type*} [Countable J] (B : Reports Unit J Y) :
    ¬ (questions.Determines B ∧ B.Determines questions) := by
  rintro ⟨left, right⟩
  obtain ⟨g, ok, z, legal, low, high⟩ := gap left
  exact (right.joint ok).answers.reject legal low high

end Fan

end Game

end Rati.LogicalInduction.Compact
