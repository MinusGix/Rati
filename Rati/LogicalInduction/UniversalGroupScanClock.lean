/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupScanWindow

/-!
# Measuring a scan on the last day each estimate is published

The last day has the smallest set of possible worlds among the dates
using one snapshot. Bound variation there, then repeat the snapshot on
the earlier dates. Agreement along the last dates suffices to recover
agreement on the entire history.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {W : WorldStream (ℕ → ℚ)} {P Q : Market ℕ ℚ} {q : Portfolio ℕ ℚ}
  {m n k i j : ℕ} {block wait : ℕ → ℕ} {C d : ℚ}

/-- The last date using snapshot `k`. -/
def publication (k : ℕ) := roundEnd (k + 1)

theorem publication_strict : StrictMono publication :=
  fun _ _ h => roundEnd_strict (Nat.succ_lt_succ h)

/-- Retain only the evidence at the end of each publication window. -/
def publications (W : WorldStream (ℕ → ℚ)) : WorldStream (ℕ → ℚ) where
  atDay k := W.atDay (publication k)
  anti _ _ le := W.anti (publication_strict.monotone le)

theorem Boxes.publications (boxes : Boxes W) : Boxes (Groups.publications W) :=
  ⟨fun k => boxes.cube (publication k), fun k => boxes.fill (publication k)⟩

private theorem variation_clock {U : WorldStream (ℕ → ℚ)} {f : ℕ → ℕ}
    (live : ∀ i, (W.atDay i).Nonempty) (mono : Monotone f) (late : ∀ i, ∃ k, i ≤ f k)
    (sub : ∀ i, W.atDay (f i) ⊆ U.atDay i) (var : FiniteVariation W eval P) :
    FiniteVariation U eval (P ∘ f) := by
  obtain ⟨m, g, cost, step⟩ := var.steps live
  obtain ⟨k, hk⟩ := late m
  apply variation_of_steps (m := k) (cost.blocks mono)
  intro i hi q d nn width
  exact within_of_steps step (hk.trans (mono hi)) (mono (Nat.le_succ i)) q d nn
    (width.mono (sub i))

theorem sample_publications (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    IsLogicalInductorStream (publications W) eval Set.univ (P ∘ publication) := by
  obtain ⟨cap, ⟨a, K, one, deep⟩, var⟩ := unrestricted_iff.mp safe
  have late (i) : ∃ k, i ≤ publication k := ⟨i, publication_strict.id_le _⟩
  exact unrestricted_iff.mpr ⟨fun i => cap (publication i), ⟨a, K, one,
    fun i hi => deep _ (hi.trans (publication_strict.id_le i))⟩,
    variation_clock live publication_strict.monotone late (fun _ => Set.Subset.rfl) var⟩

theorem repeat_publications (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (output : IsLogicalInductorStream (publications W) eval Set.univ Q)
    (agree : Approaches (publications W) eval (P ∘ publication) Q) :
    IsLogicalInductorStream W eval Set.univ (Q ∘ last) ∧ Approaches W eval P (Q ∘ last) := by
  have var : FiniteVariation W eval (Q ∘ last) :=
    variation_clock (W := publications W) (fun i => live (publication i)) last_mono last_late
      (fun i => W.anti (le_end_last i)) (variation_of_li output)
  refine reconstruct live safe (fun j => ⟨0, 2, zero_le_two, boxes.width 0 j⟩) var ?_
  intro j m ε pos
  obtain ⟨k, near⟩ := agree.claim j (n := 0) (b := 1)
    (fun w hw => boxes.publications.cube _ w hw j) ε pos
  refine ⟨publication (max k m), (le_max_right ..).trans (publication_strict.id_le _), ?_⟩
  rw [Function.comp_apply, publication, last_roundEnd]
  exact near _ (le_max_left ..)

end Rati.LogicalInduction.Universal.Groups
