/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenReverse

/-!
# What survives a round trip between equally cheap records?

Both conversions use the same unknown population parameter. The
first data set handed on must itself be a faithful imitation of
the requested records. The price of a round trip is the product
of the two directional rates.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open SampleConversion Filter Topology

theorem high_pos : 0 < ratio (1 / 2) := by linarith only [ratio_end.1.1]

def efficiency := ratio 0 / ratio (1 / 2)

theorem efficiency_pos : 0 < efficiency := div_pos ratio_zero_pos high_pos

theorem efficiency_box : efficiency ∈ Ioo (0.70301 : ℝ) 0.70302 := by
  obtain ⟨hi, hz⟩ := scale_end
  have hp : 0 < scale (1 / 2) := by linarith only [hi.1]
  have hs : 0 < slope := by linarith only [slope_box.1]
  have eq : efficiency = (3/4) * scale 0 / scale (1 / 2) := by
    unfold efficiency ratio
    norm_num
    field_simp
  rw [eq, mem_Ioo, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [hi.1, hi.2, hz.1, hz.2]

namespace Device
variable (D : Device)

/-- A sequence of intermediate lengths exists if and only if we
can afford the product rate. The second simulator must work on
a genuine intermediate sample. -/
theorem cycle {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    (∃ J, Vanishing D.gates D.flags M J ∧ Vanishing D.flags D.gates J N) ↔
      AtLeast M N (1 / ratio 0 * ratio (1 / 2)) := by
  rw [atLeast_product hn high_pos]
  constructor
  · rintro ⟨J,a,b⟩
    have hb := (D.make_gates hn).mp b
    exact ⟨J, (D.make_flags (hb.growing high_pos hn)).mp a, hb⟩
  rintro ⟨J,a,b⟩
  exact ⟨J, (D.make_flags (b.growing high_pos hn)).mpr a, (D.make_gates hn).mpr b⟩

theorem cycle_blocks {a b : ℕ} (hb : 0 < b) :
    (∃ J, Vanishing D.gates D.flags (fun n => n * a) J ∧
      Vanishing D.flags D.gates J (fun n => n * b)) ↔ (b:ℝ) ≤ efficiency * a := by
  rw [D.cycle (growing_multiples hb), atLeast_multiples hb, efficiency,
    div_mul_eq_mul_div (ratio 0), le_div_iff₀ high_pos, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_le_iff₀ ratio_zero_pos]
  ring_nf

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
