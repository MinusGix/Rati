/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenDesign

/-!
# Exactly how many gate outcomes have to survive?

For the family indexed by noise, the ordered record can be drawn
from the gate by fixed postprocessing. We quantify the exact rate
of independent retention even for simulators that process an
entire sample at once.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open Channel.BinaryMixture

abbrev post := threshold.post

theorem at_threshold : threshold.sensitivity = keep := by
  rw [Design.sensitivity, show threshold.q = star.q from crossing_marks.1,
    show threshold.r = star.r from crossing_marks.2, keep]

theorem post_tv : tvDist (post false) (post true) = keep :=
  threshold.post_tv.trans at_threshold

namespace Device

variable (D : Device)

def gates : Channel Noise Bool ℝ := ⟨D.gateLaw⟩

def flags : Channel Noise (Bool × Bool) ℝ := ⟨D.flagLaw⟩

theorem simulate : post.comp D.gates = D.flags := by
  ext n z
  rcases z with ⟨i, j⟩
  cases i <;> cases j <;>
    simp [Channel.comp_apply, gates, flags, D.gate_yes, D.gate_no,
      D.flag_first, D.flag_last, D.quiet, D.no_double, post, Design.post, Design.draw, at_threshold,
      show threshold.q = star.q from crossing_marks.1,
      show threshold.r = star.r from crossing_marks.2, keep] <;> ring

theorem rich (n : ℕ) : Enough D.gates n := by
  apply enough_of_infinite
  refine (Set.Ioo_infinite (by norm_num : (1 : ℝ) / 4 < 1 / 2)).mono ?_
  intro t ht
  let w : Noise := ⟨1 - 2*t, by linarith only [ht.2], by linarith only [ht.1]⟩
  refine ⟨w, ?_⟩
  change D.gateLaw w true = t
  rw [D.gate_yes]
  simp [w]

variable {m n : ℕ} {r : ℝ}

/-- Randomly marked erasures of the public gate, after encoding. -/
def partialGates (hr : r ∈ Icc (0 : ℝ) 1) := (retain r hr).comp D.gates

theorem retention (hn : 0 < n) (hr : r ∈ Icc (0 : ℝ) 1) :
    ((D.partialGates hr).iid n).BlackwellDominates (D.flags.iid n) ↔ keep ≤ r := by
  rw [partialGates, ← D.simulate, retain_iid_iff (D.rich n) hn, post_tv]

/-- A fixed count of full gate records differs from a random count
of independently retained gates. -/
theorem gate_count :
    (D.gates.iid m).BlackwellDominates (D.flags.iid n) ↔ n ≤ m := by
  constructor
  · intro h
    have hh : ((Channel.id.comp D.gates).iid m).BlackwellDominates
        ((post.comp D.gates).iid n) := by rwa [Channel.id_comp, D.simulate]
    exact sample_size (D.rich _) threshold.post_changes hh
  intro h
  exact (D.gates.iid_blackwellDominates_of_le h).trans
    ((show D.gates.BlackwellDominates D.flags from ⟨post, D.simulate⟩).iid n)

/-- No finite number of flags can simulate even one gate. -/
theorem no_return (m : ℕ) (hn : 0 < n) :
    ¬ (D.flags.iid m).BlackwellDominates (D.gates.iid n) := by
  intro h
  have hh : ((post.comp D.gates).iid m).BlackwellDominates
      ((Channel.id.comp D.gates).iid n) := by rwa [Channel.id_comp, D.simulate]
  have e := row_nonneg (D.rich _) hn hh threshold.extend_post true
  norm_num [row, Channel.id] at e

/-- The obstruction survives any positive independent gate retention. -/
theorem no_partial_return (m : ℕ) (hn : 0 < n) (hr : r ∈ Icc (0 : ℝ) 1) (hp : 0 < r) :
    ¬ (D.flags.iid m).BlackwellDominates ((D.partialGates hr).iid n) := by
  rw [partialGates, ← D.simulate]
  intro h
  have e := row_nonneg (D.rich _) hn h threshold.extend_post (some true)
  simp [row, retain] at e
  linarith

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
