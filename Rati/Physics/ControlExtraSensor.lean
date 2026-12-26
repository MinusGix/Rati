/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSelect

/-!
# When can a sensor change an exact intervention?

An extra sensor can be consulted at every tick. To detect its first
possible advantage it suffices to test one binary conditional at the
beginning. The two alternatives use only the original interface.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

open ControlFactors

variable {S O A V W : Type} (P : Plant S O A) (read : S → V)

/-- The new channel is available at every tick with full recall. -/
def enrich : Plant S (O × V) A := ⟨fun s => (P.sense s, read s), P.advance⟩

theorem layer_le_enrich (k) : P.layer k ⊆ (P.enrich read).layer k := by
  have sim : (P.enrich read).Simulates P id :=
    ((P.enrich read).simulates_iff P id Prod.fst (fun _ => rfl)).mpr
      (fun a => ⟨_, (P.enrich read).fixed_command a, fun _ => rfl⟩)
  intro f ok
  obtain ⟨g, good, eq⟩ := sim k f ok
  exact (show g = f from funext eq) ▸ good

theorem selects_of_enrich (k) (same : (P.enrich read).layer k = P.layer k) :
    Selects (P.layer k) read := by
  rw [← same]
  intro f ok
  exact (P.enrich read).layer_selects k (fun t => f t.2) (fun t => ok _)

/-- Equality at every exact duration up to and including n. -/
def UnchangedThrough (n : ℕ) : Prop :=
  ∀ k ≤ n, (P.enrich read).layer k = P.layer k

/-- The additional channel is redundant up to n iff at every one of
these durations the original plant can implement an arbitrary choice
of original responses indexed by the extra reading. -/
theorem unchangedThrough_iff (n : ℕ) :
    P.UnchangedThrough read n ↔ ∀ k ≤ n, Selects (P.layer k) read := by
  refine ⟨fun h k hk => P.selects_of_enrich read k (h k hk), fun choices k hk => ?_⟩
  apply Set.Subset.antisymm _ (P.layer_le_enrich read k)
  have send : P.HasCommands (P.enrich read) id :=
    fun a => ⟨_, P.fixed_command a, fun _ => rfl⟩
  have info (l) (hl : l ≤ k) : Selects (P.layer l) ((P.enrich read).sense ∘ id) := by
    intro f ok
    exact choices l (hl.trans hk)
      (fun v s => f (P.sense s, v) s) (fun v => P.layer_selects l
        (fun o => f (o, v)) (fun _ => ok _))
  intro g hg
  obtain ⟨f, live, eq⟩ := P.simulate_until (P.enrich read) id k send info g hg
  exact (show f = g from funext eq) ▸ live

/-- Finite character of individual timed tables, including for a
possibly infinite state space with a finite command alphabet. -/
def FiniteLayers : Prop := ∀ n, FiniteCharacter (P.layer n)

theorem finiteLayers_states [Finite S] : P.FiniteLayers := fun _ => finiteCharacter_of_finite _

theorem finiteLayers_commands [Finite A] : P.FiniteLayers :=
  fun n => P.menu_finiteCharacter n id (fun _ => id)

variable [Nonempty A]

theorem layer_nonempty (n : ℕ) : (P.layer n).Nonempty :=
  P.menu_nonempty n id (fun _ => id)

variable (fin : P.FiniteLayers)
include fin

theorem unchangedThrough_iff_blocks (n : ℕ) :
    P.UnchangedThrough read n ↔ ∀ k ≤ n, ∀ i j, j ∈ block (P.layer k) i → read i = read j := by
  simp only [unchangedThrough_iff, selects_iff (fin _) (P.layer_nonempty _)]

theorem unchangedThrough_pair_iff (other : S → W) (n : ℕ) :
    P.UnchangedThrough (fun s => (read s, other s)) n ↔
      P.UnchangedThrough read n ∧ P.UnchangedThrough other n := by
  simp only [P.unchangedThrough_iff_blocks _ fin, Prod.mk.injEq, forall_and]

/-- A single binary use of the extra reading, at the start, suffices
to witness a strict gain by this deadline. Each branch may continue
to use the original plant's sensor, with its own memory. -/
theorem gainThrough_iff (n : ℕ) :
    ¬ P.UnchangedThrough read n ↔
      ∃ k ≤ n, ∃ v f g, f ∈ P.layer k ∧ g ∈ P.layer k ∧
        splice {x | read x = v} f g ∉ P.layer k := by
  have equiv : P.UnchangedThrough read n ↔
      ∀ k ≤ n, ∀ v, Cut (P.layer k) {x | read x = v} := by
    rw [P.unchangedThrough_iff_blocks read fin]
    constructor
    · intro h k hk v
      exact (cut_iff (fin k) _).mpr (fun i hi j edge => (h _ hk i j edge).symm.trans hi)
    · intro h k hk i j edge
      exact ((h _ hk (read j)).together edge).mpr rfl
  rw [equiv]
  unfold Cut
  push Not
  simp only [exists_and_left]

end Rati.Physics.Embedded.Plant
