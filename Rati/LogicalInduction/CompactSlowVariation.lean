/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSlowInterval
import Rati.LogicalInduction.CompactPanelUniversal

/-!
# No allowed history can protect every schedule

A portfolio of unit spread must move by at least half a mesh in
value each night inside a block. The total across a block is bounded
away from zero, however late the block starts.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Slow

open BooleanFrontier
open Universal

variable {n b t : ℕ} {p : Unit → ℚ} {a : Gamble Unit ℚ}

variable {P : Market Unit ℚ}

noncomputable def lot (i : ℕ) : Portfolio Unit ℚ :=
  Finsupp.single () (1 / (2 * radius (block i)))

theorem spread (i) : Spread (worlds.atDay i) payoff (lot i) 1 := by
  intro w hw v hv
  have pos := radius_pos (block i)
  change |w| ≤ radius (block i) at hw
  change |v| ≤ radius (block i) at hv
  rw [lot, Universal.value_single, Universal.value_single, payoff, payoff,
    ← mul_sub, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [(abs_le.mp hw).2, (abs_le.mp hv).1]

theorem night (fit : Panel.Fits menus P)
    (hi : n ∈ Ico (start b) (start b + (span b - 1))) :
    mesh b / 2 ≤ |Universal.tick P n (lot n)| := by
  obtain ⟨l, r⟩ := mem_Ico.mp hi
  have day : block n = b := locate l (by rw [start_succ]; omega)
  have same : block (n + 1) = block n := by
    rw [day]
    exact locate (by omega) (by rw [start_succ]; omega)
  have step : tick (n + 1) = tick n + 1 := by
    rw [tick, tick, same, day]
    omega
  have lo := separated same step (fit _) (fit _)
  rw [day] at lo
  have eq : Universal.tick P n (lot n) =
      (coord b (P (n + 1)) - coord b (P n)) / 2 := by
    simp only [Universal.tick, lot, Universal.value_single, day, coord]
    ring
  rw [eq, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
  exact div_le_div_of_nonneg_right lo (by norm_num)

theorem variation (fit : Panel.Fits menus P) (b : ℕ) :
    1 / 4 ≤ ∑ i ∈ Ico (start b) (start b + (span b - 1)),
      |Universal.tick P i (lot i)| := by
  refine le_trans ?_ (sum_le_sum fun _ hi => night fit hi)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left,
    Nat.cast_sub (by have := long b; omega), Nat.cast_one]
  linarith only [mesh_span b, mesh_le b]

theorem infinite (fit : Panel.Fits menus P) : ¬ FiniteVariation worlds payoff P := by
  intro h
  obtain ⟨b, _, small⟩ := h.small 0 (by norm_num : (0 : ℚ) < 1 / 8)
  have low := (small.later (show b ≤ start b from increasing.id_le b))
    (start b + (span b - 1)) (Nat.le_add_right ..) ⟨0, present _⟩ lot (fun i _ => spread i)
  exact absurd ((variation fit b).trans low) (by norm_num)

theorem no_universal : ¬ Panel.UniversalMarket worlds payoff menus := by
  rintro ⟨P, fit, safe⟩
  exact infinite fit (unrestricted_iff.mp safe).2.2

end Slow

end Rati.LogicalInduction.Compact
