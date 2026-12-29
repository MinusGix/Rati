/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCalendar

/-!
# Personal horizons, prices and priorities

Use one budgeted firm for each fixed trading horizon. Separate firms
can have arbitrarily large horizons. The effective priority in the
daily choice of quotes varies continuously with their total spread.

-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Personal

open Existence Adaptive Reader Finset

abbrev Team (i : ℕ) := ℕ → Calendar.Menu (fun n => n + i)

def fade (i : ℕ) (d : ℚ) : ℚ := max 0 (min 1 (2 - 16 * d / Horizon.scale i))

def weight (i : ℕ) : ℚ := Horizon.scale i / 2

def prior (i : ℕ) : ℚ := weight i * Horizon.scale i

theorem weight_pos (i : ℕ) : 0 < weight i := half_pos (Horizon.scale_pos _)

theorem prior_pos (i : ℕ) : 0 < prior i :=
  mul_pos (weight_pos i) (Horizon.scale_pos _)

theorem fade_box (i : ℕ) (d : ℚ) : 0 ≤ fade i d ∧ fade i d ≤ 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem fade_one {i : ℕ} {d : ℚ} (small : d ≤ Horizon.scale i / 16) : fade i d = 1 := by
  have le : 16 * d / Horizon.scale i ≤ 1 := (div_le_one (Horizon.scale_pos i)).mpr (by linarith)
  rw [fade, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem fade_zero {i : ℕ} {d : ℚ} (big : Horizon.scale i / 8 ≤ d) : fade i d = 0 := by
  have le : 2 ≤ 16 * d / Horizon.scale i := (le_div_iff₀ (Horizon.scale_pos i)).mpr (by linarith)
  exact max_eq_left ((min_le_right ..).trans (by linarith))

end Rati.LogicalInduction.Universal.Effective.Corner.Personal
