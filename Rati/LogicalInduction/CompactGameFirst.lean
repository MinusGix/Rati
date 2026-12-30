/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameView
import Rati.LogicalInduction.CompactReadsCover

/-!
# Choosing the first available branch

Each alternative has a guard determined by
finitely many price entries at any input. If a guard holds at a
limit, require it to hold eventually along each tested approach.
The selected index may change discontinuously. It stays within a
finite set determined by the first successful guard at the limit.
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

open Filter

variable {J Y : Type*} {mode : View Φ}

theorem Chooses.map {pick : (Φ → ℚ) → J} (ok : Chooses mode pick) (f : J → Y) :
    Chooses mode (fun p => f (pick p)) := by
  refine ⟨fun h => (ok.1 h).map f, fun p v lim => ?_⟩
  obtain ⟨j, fixed⟩ := ok.2 p v lim
  exact ⟨f j, fixed.mono fun _ eq => congrArg f eq⟩

theorem choose_first [Countable J] (test : J → (Φ → ℚ) → Prop)
    (read : ∀ j, Reads (test j))
    (persists : ∀ j p v, mode.Limit p v → test j p → ∀ᶠ r in v, test j r)
    (cover : ∀ p, ∃ j, test j p) :
    ∃ pick, Chooses mode pick ∧ ∀ p, test (pick p) p := by
  classical
  obtain ⟨code, inj⟩ := Countable.exists_injective_nat J
  have per (p) : ∃ n, ∃ j, code j = n ∧ test j p := by
    obtain ⟨j, ok⟩ := cover p
    exact ⟨code j, j, rfl, ok⟩
  choose pick first hit using fun p => Nat.find_spec (per p)
  have best (p j) (ok : test j p) : code (pick p) ≤ code j := by
    rw [first]
    exact Nat.find_min' (per p) ⟨j, rfl, ok⟩
  have small (p) := (range (code (pick p) + 1)).finite_toSet.preimage inj.injOn
  let F (p) := (small p).toFinset
  have inside (p j) : j ∈ F p ↔ code j ≤ code (pick p) :=
    (small p).mem_toFinset.trans (mem_range.trans Nat.lt_succ_iff)
  refine ⟨pick, ⟨fun _ p => ?_, fun p v lim => ?_⟩, hit⟩
  · obtain ⟨S, same⟩ := Reads.finite read (F p) p
    refine ⟨S, fun q agree => inj ?_⟩
    have le := best q (pick p) ((same q agree _ ((inside p _).mpr le_rfl)) ▸ hit p)
    have ge := best p (pick q) ((same q agree _ ((inside p _).mpr le)).symm ▸ hit q)
    exact le_antisymm ge le
  have few : ∀ᶠ r in v, pick r ∈ F p :=
    (persists (pick p) p v lim (hit p)).mono fun r h => (inside p _).mpr (best r _ h)
  obtain ⟨j, _, fixed⟩ := settle few
  exact ⟨j, fixed⟩

/-- Countable claim languages suffice for arbitrary guard families.
Passing to the countable subcover happens before ordering guards. -/
theorem choose_cover [Countable Φ] (test : J → (Φ → ℚ) → Prop)
    (read : ∀ j, Reads (test j))
    (persists : ∀ j p v, mode.Limit p v → test j p → ∀ᶠ r in v, test j r)
    (cover : ∀ p, ∃ j, test j p) :
    ∃ pick, Chooses mode pick ∧ ∀ p, test (pick p) p := by
  obtain ⟨S, small, keep⟩ := Reads.thin read
  have := small.to_subtype
  have all (p) : ∃ j : S, test j.val p := by
    obtain ⟨j, hj, ok⟩ := keep p (cover p)
    exact ⟨⟨j, hj⟩, ok⟩
  obtain ⟨pick, allowed, hit⟩ := choose_first (fun j : S => test j.val)
    (fun _ => read _) (fun j => persists j.val) all
  exact ⟨_, allowed.map Subtype.val, hit⟩

end Game

end Rati.LogicalInduction.Compact
