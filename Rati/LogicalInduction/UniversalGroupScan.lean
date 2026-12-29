/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupScanNecessity
import Rati.LogicalInduction.UniversalGroupScanRelease

/-!
# A sharp criterion for the computable coordinate scan

On shrinking signed boxes with recognizable daily exclusions, three
conditions characterize the scan. The evidence stays live, persistent
supports admit a computable grouping, and relative shrinkage across a
publication window is bounded after a computable wait for each prefix.

Necessity of the window bound already holds on exact replies. For
sufficiency the same release schedule works for all safe moving targets
and every transcript satisfying the prescribed error bounds.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {W : WorldStream (ℕ → ℚ)} {P Q : Market ℕ ℚ} {q : Portfolio ℕ ℚ}
  {m n k i j : ℕ} {block wait : ℕ → ℕ} {C d : ℚ}

/-- A schedule works whenever the visible overlap is bounded and
the release of every coordinate waits through the two necessary windows. -/
theorem WindowEstimate.decodes (bound : WindowEstimate W wait C) (one : 1 ≤ C)
    (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (late : ∀ j, j < block j) (delay : ∀ j, wait (j + 1) < block j)
    {K : ℕ} (overlap : VisibleOverlap (publications W) block K) :
    (Refresh.coordinates ℚ).Decodes W eval (decode block) := by
  refine ⟨causal late, fun P safe y accept => ?_⟩
  obtain ⟨trim, near⟩ := overlap.truncate boxes.publications (fun i => live (publication i))
    late (sample_publications live safe)
  have close := bound.snapshot_close one boxes live late delay safe accept
  exact repeat_publications boxes live safe (close.safe_iff.mp trim) (near.trans close.approaches)

/-- Construct a single scan using only daily exclusions, the persistent
grouping and the window bound. -/
theorem EffectiveGrouping.scan_of_window (group : EffectiveGrouping (persistent W))
    (boxes : Boxes W) (base : (persistent W).Nonempty)
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset)
    (window : WindowBound W) : Program.Scan W := by
  obtain ⟨wait, C, eff, one, bound⟩ := window
  obtain ⟨block, comp, mono, late, delay, K, overlap⟩ := group.release_of_exclusions drop eff
  obtain ⟨ask, out, impl⟩ := Program.compile comp late
  exact ⟨block, ask, out, comp, mono, late, impl,
    bound.decodes one boxes (persistent_nonempty.mp base) late delay overlap⟩

/-- **Scan characterization with negative evidence.** This is about the
fixed coordinate questions and snapshot decoder of `Program.Scan`. -/
theorem Program.scan_iff_window (boxes : Boxes W)
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset) :
    Scan W ↔ (persistent W).Nonempty ∧ EffectiveGrouping (persistent W) ∧ WindowBound W := by
  constructor
  · intro scan
    obtain ⟨_, _, success⟩ := scan.succeeds
    obtain ⟨base, group⟩ := success.necessary boxes drop
    exact ⟨base, group, scan.window boxes⟩
  rintro ⟨base, group, window⟩
  exact group.scan_of_window boxes base drop window

end Rati.LogicalInduction.Universal.Groups
