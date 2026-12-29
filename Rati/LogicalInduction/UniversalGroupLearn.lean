/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupRead

/-!
# A causal decoder from a grouping

Only the round assigned to each claim is needed by the learner.
Delay an entire group together until its last index is available.
The grouping controls how much it costs to start quoting new claims,
while the target's own variation controls subsequent corrections.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}
variable {block : ℕ → ℕ} {y z g : ℕ → R} {d : R}

/-- A grouping can accommodate any individual waiting times without
increasing its overlap bound. All members of a group wait together. -/
theorem Grouped.delay (grouped : Grouped S) (wait : ℕ → ℕ) :
    ∃ block : ℕ → ℕ, (∀ j, j < block j) ∧ (∀ j, wait j ≤ block j) ∧
      ∃ K : ℕ, ∀ F ∈ S, (F.image block).card ≤ K := by
  obtain ⟨group, finite, K, overlap⟩ := grouped
  choose endOf after using finite
  let whenReady b := endOf b + (range (endOf b)).sup wait
  refine ⟨whenReady ∘ group, fun j => ?_, fun j => ?_, K, fun F hF => ?_⟩
  · exact (after (group j) j rfl).trans_le (Nat.le_add_right ..)
  · exact (le_sup (f := wait) (mem_range.mpr (after (group j) j rfl))).trans
      (Nat.le_add_left ..)
  rw [← image_image]
  exact card_image_le.trans (overlap F hF)

variable [Archimedean R]

/-- One quote per day suffices. Noise can depend on the whole path. -/
theorem decodes (base : S.Nonempty) (late : ∀ j, j < block j)
    {K : ℕ} (overlap : ∀ F ∈ S, (F.image block).card ≤ K) :
    (Refresh.coordinates R).Decodes (stream R S) eval (decode block) := by
  refine ⟨causal late, fun P safe y accept => ?_⟩
  have here := Set.nonempty_of_mem (available (R := R) base 0)
  obtain ⟨sub, a⟩ := static_clock here rounds.monotone (fun i => ⟨i, rounds.id_le i⟩) safe
  obtain ⟨trim, b⟩ := truncate_safe_of_nonempty base block overlap sub
  have c := snapshot_close base late safe accept
  have copy := c.safe_iff.mp trim
  obtain ⟨out, d⟩ := static_clock here last_mono last_late copy
  exact ⟨out, a.trans (b.trans (c.approaches.trans d))⟩

theorem Grouped.decodes (grouped : Grouped S) (base : S.Nonempty) :
    ∃ D, (Refresh.coordinates R).Decodes (stream R S) eval D := by
  obtain ⟨_, late, _, _, overlap⟩ := grouped.delay (fun _ => 0)
  exact ⟨_, Groups.decodes base late overlap⟩

end Rati.LogicalInduction.Universal.Groups
