/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameDepth
import Rati.LogicalInduction.CompactGameCausal

/-!
# Stable payoff profiles and a fixed menu

If live profiles eventually stop changing, a single fixed price
serves all trading schedules whenever countable causal families
can be protected. For logics supporting simultaneous unit peaks,
finite stabilization is itself forced by the game.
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

open Universal (Centered)

variable {A : Set (Φ → ℚ)} {s : Set World}

def Settles (W : WorldStream World) (eval : World → Φ → ℚ) :=
  ∃ m, ∀ n ≥ m, eval '' W.atDay n = eval '' W.atDay m

theorem center_transfer {s t : Set World} (eq : eval '' s = eval '' t)
    (h : Centered s eval p K) : Centered t eval p K := by
  rw [centered_iff] at h ⊢
  intro a low w hw
  obtain ⟨r, hr, same⟩ := eq.symm.subset (Set.mem_image_of_mem eval hw)
  rw [← same]
  refine h _ (fun z hz => ?_) r hr
  obtain ⟨u, hu, match₀⟩ := eq.subset (Set.mem_image_of_mem eval hz)
  exact (low u hu).trans_eq (congrArg (value a) match₀)

theorem fixed_of_settles (stable : Settles W eval)
    (ok : Viable W eval (fun _ => A)) :
    ∃ p ∈ A, IsLogicalInductorStream W eval Set.univ (fun _ => p) := by
  obtain ⟨m, eq⟩ := stable
  obtain ⟨_, cap, n, c, pos, safe⟩ := ok
  obtain ⟨d, dp, late⟩ := start_later safe pos (le_max_left n m)
  obtain ⟨p, fit, centered⟩ := center_of_safe late dp
  refine ⟨p, fit, Universal.constant_iff.mpr ⟨cap, max n m, d⁻¹ - 1, fun i le => ?_⟩⟩
  exact center_transfer ((eq _ (le_max_right n m)).trans
    (eq i ((le_max_right ..).trans le)).symm) centered

theorem constant_viable (fit : p ∈ A)
    (safe : IsLogicalInductorStream W eval Set.univ (fun _ => p)) :
    Viable W eval (fun _ => A) :=
  causal_exact.mp fun _ _ => ⟨_, fun _ => fit, protects_iff.mpr fun _ => safe _ trivial⟩

theorem settles_iff (stable : Settles W eval) :
    Viable W eval (fun _ => A) ↔
      ∃ p ∈ A, IsLogicalInductorStream W eval Set.univ (fun _ => p) :=
  ⟨fixed_of_settles stable, fun ⟨_, fit, safe⟩ => constant_viable fit safe⟩

theorem stationary_iff : Viable (.const s) eval (fun _ => A) ↔
    ∃ p ∈ A, ∃ K, Centered s eval p K := by
  constructor
  · rintro ⟨_, _, _, _, pos, ok⟩
    obtain ⟨p, fit, center⟩ := center_of_safe ok pos
    exact ⟨p, fit, _, center⟩
  rintro ⟨p, fit, K, center⟩
  exact constant_viable fit (Universal.constant_iff.mpr
    ⟨fun _ => center.finiteUpside, 0, K, fun _ _ => center⟩)

theorem Viable.finite (ok : Viable W eval D)
    (pack : ∀ n, Packs (eval '' W.atDay n)) :
    ∃ n, (eval '' W.atDay n).Finite := by
  obtain ⟨_, _, n, _, pos, safe⟩ := ok
  obtain ⟨_, _, center⟩ := center_of_safe safe pos
  exact ⟨n, finite_of_centered center (pack n)⟩

theorem Viable.settles (ok : Viable W eval D)
    (pack : ∀ n, Packs (eval '' W.atDay n)) : Settles W eval := by
  obtain ⟨_, m, eq⟩ := (finite_iff_stable W eval).mp (ok.finite pack)
  exact ⟨m, fun i le => (eq i le).trans (eq m le_rfl).symm⟩

theorem packed_iff (pack : ∀ n, Packs (eval '' W.atDay n)) :
    Viable W eval (fun _ => A) ↔
      ∃ p ∈ A, IsLogicalInductorStream W eval Set.univ (fun _ => p) :=
  ⟨fun ok => fixed_of_settles (ok.settles pack) ok,
    fun ⟨_, fit, safe⟩ => constant_viable fit safe⟩

end Game

end Rati.LogicalInduction.Compact
