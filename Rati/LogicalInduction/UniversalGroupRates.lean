/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupWindows

/-!
# From eventual domination to one decoder

A numerical upper bound on publication dates can destroy the grouping
of coordinates if applied pointwise. Instead, extend each successive
interval past all the dates requested in the previous prefix. Publish
each interval at the end of the next one. This works simultaneously
for every schedule eventually dominated by the given function.

The transformation of rates into schedules is explicit. No hypothesis
on how to compute a rate for an individual evidence stream is needed.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

/-- Right endpoints of consecutive intervals. Each new endpoint passes
every requested date inside all the preceding intervals. -/
def releaseCuts (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let p := releaseCuts g k
    p + 1 + (range p).sup g

theorem releaseCuts_strict (g : ℕ → ℕ) : StrictMono (releaseCuts g) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [releaseCuts]
  exact (Nat.lt_succ_self _).trans_le (Nat.le_add_right ..)

theorem releaseCuts_wait (g : ℕ → ℕ) {j k : ℕ} (hj : j < releaseCuts g k) :
    g j < releaseCuts g (k + 1) := by
  rw [releaseCuts]
  exact (le_sup (f := g) (mem_range.mpr hj)).trans_lt
    (Nat.lt_add_of_pos_left (Nat.succ_pos _))

/-- Publish all coordinates in the same interval together, at the next
endpoint. This function can be evaluated from the rate alone. -/
def release (g : ℕ → ℕ) (j : ℕ) : ℕ :=
  releaseCuts g (intervalIndex (releaseCuts_strict g) j + 1)

theorem release_mono (g : ℕ → ℕ) : Monotone (release g) := by
  have cut := intervalIndex_le (releaseCuts_strict g)
  intro i j le
  exact (releaseCuts_strict g).monotone (Nat.succ_le_succ
    ((cut i _).mpr (le.trans_lt ((cut j _).mp le_rfl))))

theorem release_late (g : ℕ → ℕ) (j : ℕ) : j < release g j :=
  ((intervalIndex_le (releaseCuts_strict g) j _).mp le_rfl).trans
    (releaseCuts_strict g (Nat.lt_succ_self _))

theorem release_wait (g : ℕ → ℕ) (j : ℕ) : g j < release g j :=
  releaseCuts_wait g ((intervalIndex_le (releaseCuts_strict g) j _).mp le_rfl)

/-- Every original group is confined to two consecutive intervals once
the new endpoints exceed the finitely many early exceptions. -/
theorem release_overlap {b g : ℕ → ℕ} (late : ∀ j, j < b j)
    (dom : ∃ m, ∀ j ≥ m, b j ≤ g j) :
    ∃ K : ℕ, ∀ F : Finset ℕ, (F.image (release g)).card ≤ K + 2 * (F.image b).card := by
  obtain ⟨m, good⟩ := dom
  let K := (range m).sup b
  have inc := releaseCuts_strict g
  have next (k) (hk : K ≤ k) (j) (hj : j < releaseCuts g k) : b j < releaseCuts g (k + 1) := by
    rcases lt_or_ge j m with early | after
    · have small : b j ≤ K := le_sup (f := b) (mem_range.mpr early)
      exact ((small.trans hk).trans (inc.id_le k)).trans_lt (inc (Nat.lt_succ_self k))
    exact (good j after).trans_lt (releaseCuts_wait g hj)
  refine ⟨K, fun F => ?_⟩
  change (F.image ((fun k => releaseCuts g (k + 1)) ∘ intervalIndex inc)).card ≤ _
  rw [← image_image]
  exact card_image_le.trans (interval_count (bound := id) (intervalIndex_le inc)
    (fun j => (late j).le) next F)

/-- A rate can be the original schedule itself. The same transformation
serves all schedules, with an additive constant for each dominated pair. -/
theorem exists_rates :
    ∃ rate T : (ℕ → ℕ) → ℕ → ℕ, (∀ g j, j < T g j) ∧
      ∀ b : ℕ → ℕ, (∀ j, j < b j) → ∀ g : ℕ → ℕ, (∃ n, ∀ j ≥ n, rate b j ≤ g j) →
        (∃ m, ∀ j ≥ m, b j ≤ T g j) ∧
        ∃ K : ℕ, ∀ F : Finset ℕ, (F.image (T g)).card ≤ K + 2 * (F.image b).card := by
  refine ⟨id, release, release_late, fun b late g dom => ⟨?_, release_overlap late dom⟩⟩
  obtain ⟨m, good⟩ := dom
  exact ⟨m, fun j hj => (good j hj).trans (release_wait g j).le⟩

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- One rate per decodable stream. Every eventual upper bound on the
rate supplies a working decoder through the same publication rule. -/
theorem Boxes.decoder_rate {W : WorldStream (ℕ → R)} (boxes : Boxes W)
    (possible : HasDecoder W) :
    ∃ f : ℕ → ℕ, ∀ g : ℕ → ℕ, (∃ n, ∀ j ≥ n, f j ≤ g j) →
      (Refresh.coordinates R).Decodes W eval (decode (release g)) := by
  obtain ⟨base, grouped⟩ := boxes.possible_iff.mp possible
  have live := persistent_nonempty.mp base
  obtain ⟨b, late, ⟨L, overlap⟩, settled⟩ := boxes.schedule live grouped
  refine ⟨b, fun g dom => ?_⟩
  obtain ⟨K, bound⟩ := release_overlap late dom
  obtain ⟨m, good⟩ := dom
  refine boxes.decodes_eventually live (release_late g) (K := K + 2 * L) (fun F hF => ?_) ?_
  · exact (bound F).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (overlap F hF)) K)
  exact settled_of_later (n := m) settled fun j hj => (good j hj).trans (release_wait g j).le

/-- The map from advice to schedules is fixed before any evidence
stream is given. A shared eventual upper bound suffices for the whole
family, without a cardinality restriction on that family. -/
theorem decoder_rates (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] :
    ∃ T : (ℕ → ℕ) → ℕ → ℕ, (∀ g j, j < T g j) ∧
      ∀ W : WorldStream (ℕ → R), Boxes W → HasDecoder W →
        ∃ f : ℕ → ℕ, ∀ g : ℕ → ℕ, (∃ n, ∀ j ≥ n, f j ≤ g j) →
          (Refresh.coordinates R).Decodes W eval (decode (T g)) :=
  ⟨release, release_late, fun _ boxes => boxes.decoder_rate⟩

end Rati.LogicalInduction.Universal.Groups
