/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainLocal

/-!
# Combining finite lists over time

At date t intersect only the screens chosen for starting dates i ≤ t.
This suffices to preserve one path from each date, even when the required
screens differ for arbitrarily small stakes. No compactness of the space
of paths or uniform length bound is assumed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Chain

open Game (capital)
open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {E : ℕ → Set (Φ → ℚ)} {A B : Set (Φ → ℚ)}
  {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ} {f : Family Φ}

theorem Path.afford (path : Path W eval D n a)
    (le : ∀ p ∈ D n, value a p ≤ value b p) : Path W eval D n b := by
  cases path with
  | last sol cheap hit => exact .last sol (fun p hp => (cheap p hp).trans (le p hp)) hit
  | next sol cheap more => exact .next sol (fun p hp => (cheap p hp).trans (le p hp)) more

theorem diagonal {G : ℕ → ℕ → Set (Φ → ℚ)} (valid : ∀ i, Trim W eval D (G i)) :
    ∃ E, Trim W eval D E ∧ ∀ i, ∀ t ≥ i, E t ⊆ G i t := by
  classical
  choose U low same using fun i t => valid i t
  let V t := (range (t + 1)).biUnion (fun i => U i t)
  refine ⟨fun t => D t ∩ Coverage.screen (V t), fun t => ⟨V t, ?_, rfl⟩, ?_⟩
  · intro a ha w hw
    obtain ⟨i, _, mem⟩ := mem_biUnion.mp ha
    exact low i t a mem w hw
  intro i t le p hp
  rw [same]
  exact ⟨hp.1, fun a ha => hp.2 a (mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le le), ha⟩)⟩

def Available (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (n : ℕ) (c : ℚ) :=
  ∃ E, Trim W eval D E ∧ Path W eval E n (c, 0)

def ScreenTest (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  (∀ i, (D i).Nonempty) ∧ (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧
    ∃ n c, 0 < c ∧ ¬ Available W eval D n c

theorem uniformize (all : ∀ i, ∀ d : ℚ, 0 < d → Available W eval D i d) :
    ∃ E, Trim W eval D E ∧ ∀ i, ∀ c : ℚ, 0 < c → Path W eval E i (c, 0) := by
  let d (i : ℕ) := 1 / ((i : ℚ) + 1)
  choose G valid hit using fun i => all i (d i) (by unfold d; positivity)
  obtain ⟨E, ok, sub⟩ := diagonal valid
  refine ⟨E, ok, fun i c pos => ?_⟩
  obtain ⟨k, big⟩ := exists_nat_gt (1 / c)
  let t := max i k
  have small : d t ≤ c := by
    have le : (k : ℚ) ≤ t := by exact_mod_cast le_max_right i k
    have h := (div_lt_iff₀ pos).mp big
    rw [show d t = 1 / ((t : ℚ) + 1) from rfl, div_le_iff₀ (by positivity)]
    linarith only [h, mul_le_mul_of_nonneg_left le pos.le, pos]
  have start : Solvent W eval i (c, 0) := fun _ _ => by simpa using pos.le
  exact (((hit t).restrict (sub t)).afford (b := (c, 0))
    (fun _ _ => by simpa using small)).wait start (le_max_left ..)

theorem screened_attack (all : ∀ i, ∀ d : ℚ, 0 < d → Available W eval D i d) :
    ∃ E, Trim W eval D E ∧ Attack W eval D E := by
  obtain ⟨E, ok, hit⟩ := uniformize all
  exact ⟨E, ok, attack (n := 0) fun i _ c cp =>
    (hit i c cp).run (ok.implements i) (fun _ _ => by simpa using cp.le) cp⟩

theorem screened_of_individual (ok : Panel.Individual W eval D) : ScreenTest W eval D := by
  refine ⟨ok.filled, ok.finiteUpside, ?_⟩
  by_contra! all
  obtain ⟨_, _, hit⟩ := screened_attack all
  exact hit.reject ok

end Chain

end Announcement

end Rati.LogicalInduction.Compact
